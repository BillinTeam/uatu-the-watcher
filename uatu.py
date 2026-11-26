#!/usr/bin/env python3
"""UATU: revisa las PRs abiertas de los compañeros con `claude` y deja un
BORRADOR de review por PR. Nada se publica en GitHub hasta que alguien lo
ve y pulsa «Publicar» (web: `server.py`, o `uatu.py publish`).

Uso:
  server.py [--port 8787]                   # interfaz web (lo habitual)
  uatu.py status                            # PRs candidatas y su estado
  uatu.py review <repo> <pr> [--full] [--publish] [--notes "..."]
  uatu.py run [--repo gofre] [--max N]      # borradores para las pendientes
  uatu.py publish <repo> <pr>               # publica un borrador existente
  uatu.py replies <repo> <pr>               # respuestas a mis comentarios
  uatu.py approve <repo> <pr> [-m msg] [--discard-draft]  # APPROVE; --discard-draft aprueba sin publicar el borrador
  uatu.py mine                              # mis PRs: en borrador (revisión propia) y publicadas (qué me han dicho)
  uatu.py self-review <repo> <pr> [--show] [-o fichero] [--notes "..."]  # revisa mi PR y escribe el texto para el agente
  uatu.py setup [--import-voice]            # comprobaciones y perfil personal (profile/)
"""
import argparse
import collections
import copy
import datetime as dt
import fcntl
import hashlib
import json
import platform
import random
import re
import shutil
import subprocess
import sys
import threading
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CONFIG_FILE = ROOT / "config.json"            # defaults del equipo (en git)
PROFILE_DIR = ROOT / "profile"                # lo personal de quien ejecuta (fuera de git)
PROFILE_FILE = PROFILE_DIR / "config.json"    # sobrescribe claves de config.json y añade me/name
VOICE_FILE = PROFILE_DIR / "voice.md"         # la voz: ejemplos, rasgos y elogios
REPOS_DIR = ROOT / "repos"
STATE_DIR = ROOT / "state"
WORK_DIR = STATE_DIR / "work"
DRAFTS_DIR = STATE_DIR / "drafts"
LOGS_DIR = ROOT / "logs"
STATE_FILE = STATE_DIR / "reviewed.json"
PRAISE_FILE = STATE_DIR / "praise.json"
SEEN_FILE = STATE_DIR / "seen.json"   # última respuesta vista por PR, para marcar las nuevas
SELF_DIR = STATE_DIR / "self"         # revisiones de mis propias PRs en borrador (texto para un agente)
PROMPTS_DIR = ROOT / "prompts"                 # plantillas del equipo (en git)
PROFILE_PROMPTS_DIR = PROFILE_DIR / "prompts"  # copias personales de esas plantillas (fuera de git)
TEMPLATE_BASE_FILE = PROFILE_PROMPTS_DIR / ".base.json"  # sobre qué versión del equipo se editó cada copia
VOICE_EXAMPLE_FILE = PROMPTS_DIR / "voice.example.md"
# Lo que configura la revisión y se puede ver y editar desde la web (panel «Plantillas»). Quien
# edita una guarda su copia en profile/prompts/ y UATU usa esa en lugar de la del equipo.
TEMPLATES = {
    "review": {"file": "review-pr.md", "kind": "md", "label": "Revisión de PRs del equipo",
               "desc": "Cómo revisa UATU las PRs de los compañeros: criterios, prioridades, qué no hace, voz, elogio y formato."},
    "self": {"file": "self-review.md", "kind": "md", "label": "Revisión de mis PRs",
             "desc": "Cómo revisa tus PRs en borrador para sacar el texto que le pegas a un agente."},
    "agreements": {"file": "code-agreements.json", "kind": "json", "label": "Code Agreements",
                   "desc": "Los acuerdos del equipo que se citan en los comentarios: id, título, regla, ámbito y ancla en Notion."},
    "voice-import": {"file": "voice-from-history.md", "kind": "md", "label": "Importar la voz",
                     "desc": "El prompt de «Importar de GitHub» en Setup: destila tu voz de tus comentarios reales."},
    "voice-preview": {"file": "voice-preview.md", "kind": "md", "label": "Probar la voz",
                      "desc": "El prompt de «Probar voz» en Setup: redacta cuatro hallazgos fijos con tu voz."},
}
PLACEHOLDER_RE = re.compile(r"\{\{[A-Z_]+\}\}")
EXTRA_SLOT = "{{EXTRA_INSTRUCTIONS}}"  # dónde caen las indicaciones de «Revisar con indicaciones…»
MAX_NOTES = 2000

MARKER_RE = re.compile(r"<!-- uatu sha=([0-9a-f]{7,40}) -->")
SEVERITY_ORDER = {"must": 0, "should": 1, "nit": 2}

# Últimas líneas de log, para enseñarlas en la web.
LOG_BUFFER = collections.deque(maxlen=400)
STATE_LOCK = threading.RLock()

FINDINGS_SCHEMA = {
    "type": "object",
    "properties": {
        "summary": {"type": "string"},
        "praise": {"type": "string"},
        "explanation": {
            "type": "object",
            "properties": {
                "what": {"type": "string"},
                "changes": {"type": "array", "items": {"type": "string"}},
                "unmentioned": {"type": "array", "items": {"type": "string"}},
                "since_last": {"type": "string"},
            },
            "required": ["what", "changes", "unmentioned", "since_last"],
        },
        "findings": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "path": {"type": "string"},
                    "start_line": {"type": "integer"},
                    "line": {"type": "integer"},
                    "severity": {"type": "string", "enum": ["must", "should", "nit"]},
                    "rule": {"type": "string"},
                    "agreement": {"type": "string"},
                    "body": {"type": "string"},
                },
                "required": ["path", "start_line", "line", "severity", "rule", "agreement", "body"],
            },
        },
    },
    "required": ["summary", "praise", "explanation", "findings"],
}

# Revisión de una PR mía: cada hallazgo es una orden de trabajo para un agente de código.
SELF_SCHEMA = {
    "type": "object",
    "properties": {
        "overview": {"type": "string"},
        "general": {"type": "array", "items": {"type": "string"}},
        "findings": {
            "type": "array",
            "items": {
                "type": "object",
                "properties": {
                    "path": {"type": "string"},
                    "start_line": {"type": "integer"},
                    "line": {"type": "integer"},
                    "severity": {"type": "string", "enum": ["must", "should", "nit"]},
                    "rule": {"type": "string"},
                    "agreement": {"type": "string"},
                    "title": {"type": "string"},
                    "problem": {"type": "string"},
                    "fix": {"type": "string"},
                },
                "required": ["path", "start_line", "line", "severity", "rule", "agreement", "title", "problem", "fix"],
            },
        },
    },
    "required": ["overview", "general", "findings"],
}


def with_agreement_ids(schema: dict) -> dict:
    """El esquema con los ids de los Code Agreements vigentes, para que la salida sólo admita los
    que existen. Se lee en cada revisión: un acuerdo recién añadido vale sin reiniciar."""
    out = copy.deepcopy(schema)
    out["properties"]["findings"]["items"]["properties"]["agreement"]["enum"] = [""] + list(load_agreements())
    return out


class Skip(Exception):
    """La PR no se revisa esta vez; el mensaje dice por qué."""


# ----------------------------------------------------------------- configuración

# Claves que el perfil personal puede sobrescribir, además de `me` y `name`.
PROFILE_KEYS = ("repos", "exclude_authors", "visible_signature", "max_prs_per_run",
                "max_changed_lines", "max_findings", "praise", "claude", "code_agreements")


def load_defaults() -> dict:
    return json.loads(CONFIG_FILE.read_text())


def load_profile() -> dict:
    return json.loads(PROFILE_FILE.read_text()) if PROFILE_FILE.exists() else {}


def load_config() -> dict:
    """Defaults del equipo (config.json) con el perfil personal encima. El merge es por clave de
    primer nivel; dentro de `claude`, `praise` y `code_agreements.scope` por subclave, para que el
    perfil pueda cambiar un solo valor."""
    cfg = load_defaults()
    for key, val in load_profile().items():
        if key in ("claude", "praise") and isinstance(val, dict):
            cfg[key] = {**(cfg.get(key) or {}), **val}
        elif key == "code_agreements" and isinstance(val, dict):
            base = cfg.get(key) or {}
            cfg[key] = {**base, **val, "scope": {**(base.get("scope") or {}), **(val.get("scope") or {})}}
        else:
            cfg[key] = val
    cfg.setdefault("me", None)
    cfg.setdefault("name", None)
    return cfg


def reload_config() -> None:
    """Relee config.json y el perfil. Los globales se leen en cada llamada, así que basta con
    reasignarlos (server.py los usa como `uatu.CONFIG`, `uatu.ME`)."""
    global CONFIG, ORG, ME
    CONFIG = load_config()
    ORG = CONFIG["github_org"]
    ME = CONFIG.get("me")


def is_ready() -> bool:
    """Hay perfil con usuario, al menos un repo y fichero de voz: se puede revisar."""
    return bool(CONFIG.get("me")) and bool(CONFIG.get("repos")) and VOICE_FILE.exists()


def reviewer_name() -> str:
    return CONFIG.get("name") or CONFIG.get("me") or "el revisor"


def load_voice() -> str:
    return VOICE_FILE.read_text().strip() if VOICE_FILE.exists() else ""


CONFIG, ORG, ME = {}, None, None
reload_config()


# ----------------------------------------------------------------- utilidades

def now() -> str:
    return dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def log(msg: str) -> None:
    line = f"[{now()}] {msg}"
    print(line, flush=True)
    LOG_BUFFER.append(line)
    LOGS_DIR.mkdir(exist_ok=True)
    with open(LOGS_DIR / "uatu.log", "a") as fh:
        fh.write(line + "\n")


GH_TIMEOUT = 120  # s; sin tope, un gh colgado (red caída, Mac dormido) bloquea la web entera


def sh(cmd, cwd=None, check=True, input_text=None, timeout=None) -> str:
    if timeout is None and cmd and cmd[0] == "gh":
        timeout = GH_TIMEOUT
    try:
        res = subprocess.run(
            cmd, cwd=cwd, text=True, capture_output=True, input=input_text, timeout=timeout
        )
    except subprocess.TimeoutExpired:
        raise RuntimeError(f"sin respuesta en {timeout}s: {' '.join(cmd)[:200]}")
    if check and res.returncode != 0:
        raise RuntimeError(
            f"command failed ({res.returncode}): {' '.join(cmd)}\n{res.stderr.strip()}"
        )
    return res.stdout


def gh_json(args, repo=None):
    cmd = ["gh"] + args
    if repo:
        cmd += ["-R", f"{ORG}/{repo}"]
    return json.loads(sh(cmd) or "null")


def load_state() -> dict:
    with STATE_LOCK:
        if STATE_FILE.exists():
            return json.loads(STATE_FILE.read_text())
        return {}


def update_state(key: str, entry: dict) -> None:
    with STATE_LOCK:
        state = load_state()
        state[key] = entry
        STATE_DIR.mkdir(exist_ok=True)
        STATE_FILE.write_text(json.dumps(state, indent=2, ensure_ascii=False, sort_keys=True))


def state_key(repo: str, number: int) -> str:
    return f"{repo}#{number}"


# ----------------------------------------------------------------- borradores

def draft_path(repo: str, number: int) -> Path:
    return DRAFTS_DIR / f"{repo}-{number}.json"


def load_draft(repo: str, number: int):
    p = draft_path(repo, number)
    return json.loads(p.read_text()) if p.exists() else None


def save_draft(draft: dict) -> None:
    DRAFTS_DIR.mkdir(parents=True, exist_ok=True)
    draft_path(draft["repo"], draft["number"]).write_text(
        json.dumps(draft, indent=2, ensure_ascii=False))


def load_praise_log() -> dict:
    with STATE_LOCK:
        return json.loads(PRAISE_FILE.read_text()) if PRAISE_FILE.exists() else {}


def record_praise(author: str) -> None:
    with STATE_LOCK:
        logd = load_praise_log()
        logd[author] = now()
        STATE_DIR.mkdir(exist_ok=True)
        PRAISE_FILE.write_text(json.dumps(logd, indent=2, ensure_ascii=False, sort_keys=True))


def praise_gate(author: str) -> str:
    """Decide si el elogio propuesto entra por defecto. Devuelve 'ok', 'cooldown' o 'rate'.
    El usuario siempre puede marcarlo a mano en el borrador."""
    cfg = CONFIG.get("praise") or {}
    last = load_praise_log().get(author)
    if last:
        days = (dt.datetime.now() - dt.datetime.strptime(last, "%Y-%m-%d %H:%M:%S")).days
        if days < cfg.get("cooldown_days", 5):
            return "cooldown"
    if random.random() > cfg.get("rate", 0.35):
        return "rate"
    return "ok"


def praise_text(draft: dict) -> str:
    pr = draft.get("praise") or {}
    return (pr.get("body") or "").strip() if pr.get("enabled") else ""


def clean_explanation(raw) -> dict:
    """La explicación interna de la PR, saneada: textos sin espacios sobrantes y listas sin vacíos."""
    raw = raw if isinstance(raw, dict) else {}
    items = lambda key: [str(x).strip() for x in (raw.get(key) or []) if str(x).strip()]
    return {
        "what": str(raw.get("what") or "").strip(),
        "changes": items("changes"),
        "unmentioned": items("unmentioned"),
        "since_last": str(raw.get("since_last") or "").strip(),
    }


def explanation_gist(draft: dict) -> str:
    """Primera frase de «qué hace», para la lista."""
    what = (draft.get("explanation") or {}).get("what", "")
    # Corta en el primer punto seguido de mayúscula (o fin), para no partir «p. ej.».
    match = re.match(r".+?[.!?](?=\s+[A-ZÁÉÍÓÚÑ¿¡«(]|$)", what, re.S)
    return (match.group(0) if match else what).strip()


def enabled_comments(draft: dict) -> list:
    return [c for c in draft["comments"] if c.get("enabled", True) and c["body"].strip()]


def draft_summary(draft: dict, head: str) -> dict:
    """Lo que la lista de PRs necesita saber de un borrador."""
    return {
        "status": draft["status"],
        "comments": len(enabled_comments(draft)),
        "total": len(draft["comments"]),
        "created_at": draft["created_at"],
        "published_at": draft.get("published_at"),
        "mode": draft["mode"],
        "stale": draft["head"] != head,
        "cost_usd": (draft.get("claude") or {}).get("cost_usd"),
        "praise": bool(praise_text(draft)),
        "gist": explanation_gist(draft),
        "manual": draft.get("claude") is None,
        "mine": sum(1 for c in draft["comments"] if c.get("source") == "me"),
    }


# ----------------------------------------------------------------- GitHub

PR_FIELDS = "number,title,body,author,isDraft,headRefName,headRefOid,baseRefName,url,updatedAt,additions,deletions"


def list_open(repo: str) -> list:
    """Todas las PRs abiertas del repo (borradores incluidos), de la más reciente a la más antigua."""
    prs = gh_json(
        ["pr", "list", "--state", "open", "--limit", "100", "--json", PR_FIELDS], repo
    )
    for pr in prs:
        pr["repo"] = repo
    prs.sort(key=lambda p: p["updatedAt"], reverse=True)
    return prs


def list_candidates(repo: str) -> list:
    """Las PRs que revisa UATU para el equipo: abiertas, no draft, de otros y no de bots."""
    excluded = set(CONFIG.get("exclude_authors", [])) | {ME}
    return [pr for pr in list_open(repo) if not pr["isDraft"] and pr["author"]["login"] not in excluded]


def get_pr(repo: str, number: int) -> dict:
    pr = gh_json(["pr", "view", str(number), "--json", PR_FIELDS], repo)
    pr["repo"] = repo
    return pr


def last_reviewed_sha(repo: str, number: int, state: dict):
    """SHA de la última revisión nuestra: primero el estado local, si no, el
    marcador oculto en las reviews publicadas en GitHub."""
    entry = state.get(state_key(repo, number))
    if entry:
        return entry["sha"]
    bodies = gh_json(
        ["api", f"repos/{ORG}/{repo}/pulls/{number}/reviews", "--paginate",
         "--jq", f'[.[] | select(.user.login=="{ME}") | .body]'],
    ) or []
    shas = [m.group(1) for b in bodies for m in [MARKER_RE.search(b or "")] if m]
    return shas[-1] if shas else None


def overview() -> list:
    """Todas las PRs candidatas con su estado local, borrador incluido."""
    state, seen = load_state(), load_seen()
    rows = []
    for repo in CONFIG["repos"]:
        prs = list_candidates(repo)
        try:
            convs = fetch_conversations(repo, [p["number"] for p in prs])
        except Exception as exc:  # noqa: BLE001 — la lista sigue valiendo sin esta capa
            # la última línea es lo que dice GitHub; antes va la consulta entera, que no aporta
            log(f"{repo}: no se pudo leer aprobaciones/respuestas: {str(exc).strip().splitlines()[-1][:300]}")
            convs = {}
        for pr in prs:
            key = state_key(repo, pr["number"])
            entry = state.get(key)
            conv = convs.get(pr["number"])
            if entry and entry["sha"] == pr["headRefOid"]:
                status = "al-dia"
            elif entry:
                status = "nuevos-commits"
            else:
                status = "pendiente"
            draft = load_draft(repo, pr["number"])
            rows.append({
                "key": key, "repo": repo, "number": pr["number"], "title": pr["title"],
                "author": pr["author"]["login"], "url": pr["url"], "head": pr["headRefOid"],
                "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
                "updated_at": pr["updatedAt"], "additions": pr["additions"],
                "deletions": pr["deletions"], "status": status, "last": entry,
                "draft": draft_summary(draft, pr["headRefOid"]) if draft else None,
                "approval": conv["approval"] if conv else None,
                "conversation": conversation_summary(conv, key, seen) if conv else None,
                "can_approve": can_approve(pr, entry, conv)[0] if conv else False,
            })
    return rows


# ----------------------------------------------------------------- conversación y aprobación

# Las reacciones sólo se piden al abrir una PR: con las ~40 PRs de un repo en una sola consulta,
# el conector `reactors` dispara el cómputo de nodos posibles de GitHub por encima de su límite
# (500.000) y la consulta entera falla, con lo que la lista se queda sin hilos ni aprobaciones.
REACTIONS_FIELDS = "reactionGroups { content viewerHasReacted reactors(first: 10) { totalCount nodes { ... on User { login } } } }"
CONVERSATION_FRAGMENT = """
fragment PR on PullRequest {
  number headRefOid
  reviews(last: 30, author: "%(me)s") { nodes { state submittedAt url commit { oid } } }
  reviewThreads(first: 100) { nodes { id isResolved isOutdated path line originalLine
    comments(first: 30) { nodes { id databaseId author { login } body createdAt url %(reactions)s } } } }
}"""

# Las ocho reacciones que admite GitHub, en el orden en que las pinta él.
REACTIONS = {"THUMBS_UP": "👍", "THUMBS_DOWN": "👎", "LAUGH": "😄", "HOORAY": "🎉",
             "CONFUSED": "😕", "HEART": "❤️", "ROCKET": "🚀", "EYES": "👀"}


def parse_reactions(groups: list) -> list:
    """Sólo las reacciones que alguien ha puesto: emoji, cuántos, quiénes y si una es mía."""
    out = []
    for g in groups or []:
        n = g["reactors"]["totalCount"]
        if not n:
            continue
        out.append({"content": g["content"], "emoji": REACTIONS.get(g["content"], "?"), "count": n,
                    "me": g["viewerHasReacted"],
                    "who": [u["login"] for u in g["reactors"]["nodes"] if u.get("login")]})
    return out


def load_seen() -> dict:
    with STATE_LOCK:
        return json.loads(SEEN_FILE.read_text()) if SEEN_FILE.exists() else {}


def mark_seen(key: str, latest: str) -> None:
    """Anota hasta qué respuesta (createdAt ISO) se ha visto ya en esa PR."""
    if not latest:
        return
    with STATE_LOCK:
        seen = load_seen()
        if seen.get(key, "") >= latest:
            return
        seen[key] = latest
        STATE_DIR.mkdir(exist_ok=True)
        SEEN_FILE.write_text(json.dumps(seen, indent=2, sort_keys=True))


def my_approval(reviews: list):
    """Mi última review con opinión (approve / request-changes / dismissed). Sólo cuenta
    si es un APPROVED vigente: un COMMENT posterior no la quita, un dismiss sí."""
    opinionated = [r for r in reviews if r["state"] in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED")]
    last = opinionated[-1] if opinionated else None
    if not last or last["state"] != "APPROVED":
        return None
    return {"at": last["submittedAt"], "sha": (last.get("commit") or {}).get("oid"), "url": last["url"]}


def comment_item(c: dict) -> dict:
    return {"id": c["databaseId"], "node_id": c["id"],
            "author": (c.get("author") or {}).get("login") or "(borrado)",
            "body": c["body"], "at": c["createdAt"], "url": c["url"],
            "reactions": parse_reactions(c.get("reactionGroups"))}


def parse_threads(nodes: list, mine_only: bool = True) -> list:
    """Los hilos que empiezan con un comentario mío, con sus respuestas. Con `mine_only=False`
    (mis propias PRs), todos: ahí los hilos los abren los demás."""
    threads = []
    for t in nodes:
        cs = t["comments"]["nodes"]
        if not cs or (mine_only and (cs[0].get("author") or {}).get("login") != ME):
            continue
        items = [comment_item(c) for c in cs]
        replies = items[1:]
        if mine_only:
            # alguien ha contestado y la última palabra no es mía: me toca mirar
            awaiting = bool(replies) and replies[-1]["author"] != ME
        else:
            # en una PR mía también me toca cuando el hilo lo acaban de abrir; los bots no esperan a nadie
            awaiting = items[-1]["author"] not in {ME, *CONFIG.get("exclude_authors", [])}
        threads.append({
            "id": t["id"], "path": t["path"], "line": t["line"] or t["originalLine"],
            "resolved": t["isResolved"], "outdated": t["isOutdated"],
            "comment": items[0], "replies": replies,
            "awaiting_me": awaiting and not t["isResolved"],
        })
    return threads


def conversation_summary(conv: dict, key: str, seen: dict) -> dict:
    """Lo que la lista necesita: cuántas respuestas hay, cuántas sin ver, cuántas esperan."""
    others = [r for t in conv["threads"] for r in t["replies"] if r["author"] != ME]
    last_seen = seen.get(key, "")
    return {
        "threads": len(conv["threads"]),
        "replies": len(others),
        "new": sum(1 for r in others if r["at"] > last_seen),
        "awaiting_me": sum(1 for t in conv["threads"] if t["awaiting_me"]),
        "unresolved": sum(1 for t in conv["threads"] if not t["resolved"]),
        "last_reply_at": max((r["at"] for r in others), default=None),
    }


def query_prs(repo: str, numbers: list, name: str, fragment: str) -> list:
    """Una sola consulta GraphQL con el fragmento `name` aplicado a cada PR de `numbers`."""
    if not numbers:
        return []
    body = "\n".join(f"p{n}: pullRequest(number: {n}) {{ ...{name} }}" for n in numbers)
    query = ("query($owner: String!, $name: String!) { repository(owner: $owner, name: $name) {\n"
             f"{body}\n}} }}" + fragment)
    data = gh_json(["api", "graphql", "-f", f"query={query}", "-F", f"owner={ORG}", "-F", f"name={repo}"])
    return [pr for pr in ((data.get("data") or {}).get("repository") or {}).values() if pr]


def fetch_conversations(repo: str, numbers: list, reactions: bool = False) -> dict:
    """Una sola consulta GraphQL por repo: mi aprobación y los hilos de mis comentarios
    en cada PR. Devuelve {número: {"approval", "threads", "head"}}. Con `reactions`
    trae también las reacciones de cada comentario (sólo para una PR, ver arriba)."""
    fragment = CONVERSATION_FRAGMENT % {"me": ME, "reactions": REACTIONS_FIELDS if reactions else ""}
    out = {}
    for pr in query_prs(repo, numbers, "PR", fragment):
        out[pr["number"]] = {
            "head": pr["headRefOid"],
            "approval": my_approval(pr["reviews"]["nodes"]),
            "threads": parse_threads(pr["reviewThreads"]["nodes"]),
        }
    return out


def get_conversation(repo: str, number: int) -> dict:
    """Conversación completa de una PR, para verla en la web; marca las respuestas como vistas."""
    pr = get_pr(repo, number)
    conv = fetch_conversations(repo, [number], reactions=True).get(number) or {"approval": None, "threads": []}
    key = state_key(repo, number)
    entry = load_state().get(key)
    can, why = can_approve(pr, entry, conv)
    seen_until = load_seen().get(key)
    summary = conversation_summary(conv, key, load_seen())
    mark_seen(key, summary["last_reply_at"])
    return {
        "key": key, "repo": repo, "number": number, "title": pr["title"], "author": pr["author"]["login"],
        "url": pr["url"], "head": pr["headRefOid"], "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
        "last": entry, "approval": conv["approval"], "threads": conv["threads"],
        "summary": summary, "seen_until": seen_until,  # respuestas posteriores: las «nuevas» de esta visita
        "can_approve": can, "approve_blocked": why,
    }


def has_replies(conv: dict) -> bool:
    """Alguien que no soy yo ha contestado en alguno de mis hilos."""
    return any(r["author"] != ME for t in conv.get("threads", []) for r in t["replies"])


def pending_draft(pr: dict):
    """El borrador pendiente de la PR, si lo hay (anclado al commit actual o a uno anterior)."""
    draft = load_draft(pr["repo"], pr["number"])
    return draft if draft and draft["status"] == "pending" else None


def can_approve(pr: dict, entry, conv: dict, discard_pending: bool = False):
    """Se aprueba lo que UATU ya revisó hasta su commit actual y no está aprobado. Si han
    contestado a mis comentarios, también con commits posteriores sin revisar: las respuestas
    bastan para decidir, y el APPROVE sale igualmente sobre el commit actual.

    Con `discard_pending` se aprueba desde un borrador pendiente sin publicarlo: quien lo pide
    ya ha leído el borrador, así que no bloquea ni el borrador ni que la PR tenga commits
    posteriores (la web avisa de que ese commit no lo ha revisado UATU)."""
    if conv["approval"]:
        return False, "ya está aprobada"
    pending = pending_draft(pr)
    if pending and discard_pending:
        return True, None
    if pending and pending["head"] == pr["headRefOid"]:
        return False, "hay un borrador pendiente para este commit: publícalo, descártalo o apruébala sin publicarlo"
    if not entry:
        return False, "UATU no ha revisado esta PR"
    if entry["sha"] != pr["headRefOid"] and not has_replies(conv):
        return False, "hay commits sin revisar y nadie ha contestado: revisa el delta antes de aprobar"
    return True, None


def approve_pr(repo: str, number: int, message: str = "", discard_pending: bool = False) -> dict:
    """Manda una review APPROVE sobre el commit actual. Es la única review que no es COMMENT,
    y siempre la pide una persona desde la web o la CLI.

    Con `discard_pending`, si hay un borrador pendiente se aprueba sin publicar sus comentarios:
    primero sale el APPROVE y después se descarta el borrador, que deja la PR como revisada hasta
    el commit del borrador."""
    pr = get_pr(repo, number)
    key = state_key(repo, number)
    conv = fetch_conversations(repo, [number]).get(number) or {"approval": None, "threads": []}
    ok, why = can_approve(pr, load_state().get(key), conv, discard_pending)
    if not ok:
        raise ValueError(why)
    pending = pending_draft(pr) if discard_pending else None
    payload = {"commit_id": pr["headRefOid"], "event": "APPROVE", "body": (message or "").strip()}
    sh(["gh", "api", "-X", "POST", f"repos/{ORG}/{repo}/pulls/{number}/reviews", "--input", "-"],
       input_text=json.dumps(payload))
    skipped = ""
    if pending:
        discard_draft(pending)
        n = len([c for c in pending["comments"] if c.get("enabled", True) and (c.get("body") or "").strip()])
        skipped = f" sin publicar el borrador ({n} comentario{'' if n == 1 else 's'} descartado{'' if n == 1 else 's'})"
    entry = load_state().get(key)
    unreviewed = " (commits sin revisar por UATU)" if not entry or entry["sha"] != pr["headRefOid"] else ""
    log(f"{key}: aprobada en {pr['headRefOid'][:10]}{unreviewed}{skipped}{' con mensaje' if payload['body'] else ''} · {pr['url']}")
    return {"key": key, "sha": pr["headRefOid"], "at": now(), "discarded_draft": bool(pending)}


def react(comment_node_id: str, content: str, on: bool) -> list:
    """Pone o quita mi reacción en un comentario (de un hilo o general de la PR) y devuelve cómo
    quedan sus reacciones. Va por GraphQL porque quitar por REST exige saber el id de la reacción."""
    if content not in REACTIONS:
        raise ValueError(f"reacción desconocida: {content}")
    mutation = "addReaction" if on else "removeReaction"
    query = ("mutation($id: ID!, $content: ReactionContent!) { %s(input: {subjectId: $id, content: $content}) {"
             " subject { ... on Reactable { reactionGroups { content viewerHasReacted"
             " reactors(first: 10) { totalCount nodes { ... on User { login } } } } } } } }" % mutation)
    data = gh_json(["api", "graphql", "-f", f"query={query}", "-F", f"id={comment_node_id}", "-F", f"content={content}"])
    if data.get("errors"):
        raise RuntimeError(data["errors"][0].get("message") or "GitHub ha rechazado la reacción")
    return parse_reactions(data["data"][mutation]["subject"]["reactionGroups"])


# ----------------------------------------------------------------- mis PRs publicadas: qué me han dicho

# Todo lo que los demás dejan en una PR mía: las reviews (con su veredicto), los hilos sobre el
# código y los comentarios generales. Como arriba, las reacciones sólo al abrir una PR.
OWN_FRAGMENT = """
fragment OWN on PullRequest {
  number headRefOid reviewDecision
  reviews(last: 50) { nodes { id databaseId author { login } state body submittedAt url } }
  comments(last: 50) { nodes { id databaseId author { login } body createdAt url %(reactions)s } }
  reviewThreads(first: 100) { nodes { id isResolved isOutdated path line originalLine
    comments(first: 30) { nodes { id databaseId author { login } body createdAt url %(reactions)s } } } }
}"""
EMPTY_OWN = {"head": None, "decision": None, "reviews": [], "comments": [], "threads": []}


def parse_reviews(nodes: list) -> list:
    """Las reviews que otros han mandado, en orden. Fuera las mías y las que aún no se han enviado."""
    out = []
    for r in nodes:
        author = (r.get("author") or {}).get("login") or "(borrado)"
        if r["state"] == "PENDING" or author == ME or not r.get("submittedAt"):
            continue
        out.append({"id": r["databaseId"], "node_id": r["id"], "author": author, "state": r["state"],
                    "body": MARKER_RE.sub("", r.get("body") or "").strip(), "at": r["submittedAt"], "url": r["url"]})
    return out


def review_verdicts(reviews: list) -> dict:
    """Quién aprueba y quién pide cambios ahora mismo: la última review con opinión de cada uno."""
    last = {}
    for r in reviews:
        if r["state"] in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            last[r["author"]] = r["state"]
    return {"approved": sorted(a for a, st in last.items() if st == "APPROVED"),
            "changes_requested": sorted(a for a, st in last.items() if st == "CHANGES_REQUESTED")}


def own_activity(conv: dict) -> list:
    """Cada cosa que otra persona ha dejado en mi PR: (autor, cuándo). Una review sin texto ni
    veredicto no cuenta: es sólo el sobre de sus comentarios en el código, que ya se cuentan."""
    acts = [(r["author"], r["at"]) for r in conv["reviews"] if r["body"] or r["state"] != "COMMENTED"]
    acts += [(c["author"], c["at"]) for c in conv["comments"]]
    acts += [(m["author"], m["at"]) for t in conv["threads"] for m in [t["comment"], *t["replies"]]]
    return [a for a in acts if a[0] != ME]


def own_summary(conv: dict, key: str, seen: dict) -> dict:
    """Lo que la lista de mis PRs publicadas necesita: veredictos, cuánto me han dicho, cuánto
    no he visto y cuántos hilos esperan respuesta. Los bots (autores excluidos) no cuentan."""
    quiet = set(CONFIG.get("exclude_authors", []))
    acts = [a for a in own_activity(conv) if a[0] not in quiet]
    last_seen = seen.get(key, "")
    return {
        "decision": conv["decision"], **review_verdicts(conv["reviews"]),
        "comments": len(acts), "new": sum(1 for a in acts if a[1] > last_seen),
        "threads": len(conv["threads"]),
        "awaiting_me": sum(1 for t in conv["threads"] if t["awaiting_me"]),
        "unresolved": sum(1 for t in conv["threads"] if not t["resolved"]),
        "last_activity_at": max((a[1] for a in own_activity(conv)), default=None),
    }


def fetch_own_conversations(repo: str, numbers: list, reactions: bool = False) -> dict:
    """Una sola consulta GraphQL por repo con lo que hay en cada PR mía. Devuelve
    {número: {"head", "decision", "reviews", "comments", "threads"}}."""
    fragment = OWN_FRAGMENT % {"reactions": REACTIONS_FIELDS if reactions else ""}
    out = {}
    for pr in query_prs(repo, numbers, "OWN", fragment):
        out[pr["number"]] = {
            "head": pr["headRefOid"], "decision": pr.get("reviewDecision"),
            "reviews": parse_reviews(pr["reviews"]["nodes"]),
            "comments": [comment_item(c) for c in pr["comments"]["nodes"]],
            "threads": parse_threads(pr["reviewThreads"]["nodes"], mine_only=False),
        }
    return out


def own_pr(repo: str, number: int) -> dict:
    """La PR, si es mía; si no, ValueError. Desde aquí sólo se contesta en las propias."""
    pr = get_pr(repo, number)
    if pr["author"]["login"] != ME:
        raise ValueError(f"{state_key(repo, number)} es de {pr['author']['login']}, no tuya")
    return pr


def get_own_conversation(repo: str, number: int) -> dict:
    """Todo lo que me han dicho en una PR mía, para verlo y contestar en la web; lo marca como visto."""
    pr = own_pr(repo, number)
    conv = fetch_own_conversations(repo, [number], reactions=True).get(number) or dict(EMPTY_OWN)
    key = state_key(repo, number)
    seen = load_seen()
    summary = own_summary(conv, key, seen)
    mark_seen(key, summary["last_activity_at"])
    return {
        "key": key, "repo": repo, "number": number, "title": pr["title"], "url": pr["url"],
        "head": pr["headRefOid"], "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
        "is_draft": pr["isDraft"], **conv, "summary": summary,
        "seen_until": seen.get(key),  # lo posterior es lo «nuevo» de esta visita
    }


def clean_reply(body) -> str:
    body = str(body or "").strip()
    if not body:
        raise ValueError("el comentario está vacío")
    return body


def reply_thread(repo: str, number: int, comment_id: int, body: str) -> None:
    """Contesta en un hilo de una PR mía. `comment_id` es el primer comentario del hilo: GitHub
    sólo admite respuestas al comentario que lo abre. Sale al momento, con mi cuenta."""
    body = clean_reply(body)
    own_pr(repo, number)
    sh(["gh", "api", "-X", "POST", f"repos/{ORG}/{repo}/pulls/{number}/comments/{int(comment_id)}/replies",
        "--input", "-"], input_text=json.dumps({"body": body}))
    log(f"{state_key(repo, number)}: respuesta publicada en el hilo {comment_id}")


def comment_pr(repo: str, number: int, body: str) -> None:
    """Deja un comentario general en una PR mía (así se contesta a una review o a otro general)."""
    body = clean_reply(body)
    own_pr(repo, number)
    sh(["gh", "api", "-X", "POST", f"repos/{ORG}/{repo}/issues/{number}/comments", "--input", "-"],
       input_text=json.dumps({"body": body}))
    log(f"{state_key(repo, number)}: comentario general publicado")


# ----------------------------------------------------------------- git

def ensure_clone(repo: str) -> Path:
    path = REPOS_DIR / repo
    if not path.exists():
        REPOS_DIR.mkdir(exist_ok=True)
        log(f"clonando {ORG}/{repo} en {path}")
        sh(["git", "clone", "--quiet", f"git@github.com:{ORG}/{repo}.git", str(path)])
    return path


def prepare_checkout(path: Path, pr: dict) -> str:
    """Trae base y head, deja el repo en el head (detached) y devuelve el merge-base."""
    number = pr["number"]
    sh(["git", "fetch", "--quiet", "--force", "origin",
        f"pull/{number}/head:refs/uatu/pr-{number}",
        f"+refs/heads/{pr['baseRefName']}:refs/remotes/origin/{pr['baseRefName']}"], cwd=path)
    sh(["git", "reset", "--quiet", "--hard"], cwd=path)
    sh(["git", "clean", "--quiet", "-fdx", "-e", ".claude/settings.local.json"], cwd=path)
    sh(["git", "checkout", "--quiet", "--detach", pr["headRefOid"]], cwd=path)
    return sh(["git", "merge-base", f"origin/{pr['baseRefName']}", pr["headRefOid"]],
              cwd=path).strip()


def is_ancestor(path: Path, older: str, newer: str) -> bool:
    res = subprocess.run(["git", "merge-base", "--is-ancestor", older, newer],
                         cwd=path, capture_output=True)
    return res.returncode == 0


def git_diff(path: Path, a: str, b: str) -> str:
    return sh(["git", "diff", "--no-color", "--no-ext-diff", "-U3", f"{a}..{b}"], cwd=path)


def count_changed_lines(diff: str) -> int:
    return sum(1 for ln in diff.splitlines()
               if (ln.startswith("+") or ln.startswith("-"))
               and not ln.startswith("+++") and not ln.startswith("---"))


def commentable_lines(diff: str) -> dict:
    """Para cada fichero del diff, el conjunto de líneas del lado NUEVO en las
    que GitHub admite un comentario (añadidas y de contexto)."""
    files, current, new_ln = {}, None, 0
    hunk_re = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")
    for ln in diff.splitlines():
        if ln.startswith("+++ "):
            target = ln[4:].strip()
            current = None if target == "/dev/null" else target[2:] if target.startswith("b/") else target
            if current is not None:
                files.setdefault(current, set())
            continue
        if ln.startswith("--- ") or ln.startswith("diff --git") or current is None:
            continue
        m = hunk_re.match(ln)
        if m:
            new_ln = int(m.group(1))
            continue
        if ln.startswith("\\"):
            continue
        if ln.startswith("+") or ln.startswith(" ") or ln == "":
            files[current].add(new_ln)
            new_ln += 1
        # las líneas '-' no avanzan el contador del lado nuevo
    return files


def pr_diff(repo: str, base_ref: str, head: str) -> str:
    """Diff unificado de la PR anclado a un commit concreto (merge-base de la base..head), tal y
    como lo sirve GitHub. No toca el clon ni el lock, así que vale aunque haya una revisión en curso."""
    try:
        return sh(["gh", "api", "-H", "Accept: application/vnd.github.diff",
                   f"repos/{ORG}/{repo}/compare/{base_ref}...{head}"])
    except RuntimeError as exc:
        raise RuntimeError(f"GitHub no devuelve el diff: {str(exc).strip().splitlines()[-1][:300]}") from exc


def parse_diff(diff: str) -> list:
    """El diff por ficheros para pintarlo: cada fila con nº viejo (o), nº nuevo (n), tipo (k: '+', '-',
    ' ' o '@' para la cabecera del hunk) y texto (t). Misma lectura de cabeceras que commentable_lines."""
    files, cur, old_ln, new_ln = [], None, 0, 0
    hunk_re = re.compile(r"^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@")
    for ln in diff.splitlines():
        if ln.startswith("diff --git "):
            cur = {"path": None, "old_path": None, "status": "modified", "additions": 0, "deletions": 0, "rows": []}
            files.append(cur)
            continue
        if cur is None:
            continue
        if ln.startswith("--- "):
            t = ln[4:].strip()
            cur["old_path"] = None if t == "/dev/null" else (t[2:] if t.startswith("a/") else t)
            continue
        if ln.startswith("+++ "):
            t = ln[4:].strip()
            cur["path"] = None if t == "/dev/null" else (t[2:] if t.startswith("b/") else t)
            continue
        m = hunk_re.match(ln)
        if m:
            old_ln, new_ln = int(m.group(1)), int(m.group(2))
            cur["rows"].append({"o": None, "n": None, "k": "@", "t": ln})
            continue
        if cur["path"] is None and cur["old_path"] is None:
            continue  # cabeceras extendidas (index, rename from/to, Binary files…)
        if ln.startswith("\\"):
            continue
        if ln.startswith("+"):
            cur["rows"].append({"o": None, "n": new_ln, "k": "+", "t": ln[1:]}); new_ln += 1; cur["additions"] += 1
        elif ln.startswith("-"):
            cur["rows"].append({"o": old_ln, "n": None, "k": "-", "t": ln[1:]}); old_ln += 1; cur["deletions"] += 1
        elif ln.startswith(" ") or ln == "":
            cur["rows"].append({"o": old_ln, "n": new_ln, "k": " ", "t": ln[1:]}); old_ln += 1; new_ln += 1
    for f in files:
        if f["path"] is None:
            f["status"], f["path"] = "removed", f["old_path"]
        elif f["old_path"] is None:
            f["status"] = "added"
        elif f["old_path"] != f["path"]:
            f["status"] = "renamed"
    return [f for f in files if f["path"]]


def diff_context(files: list, path: str, start: int, end: int, around: int = 3) -> list:
    """Como code_context, pero a partir del diff (lado nuevo), así no depende del clon."""
    f = next((f for f in files if f["path"] == path), None)
    if not f:
        return []
    return [{"n": r["n"], "text": r["t"], "hit": start <= r["n"] <= end}
            for r in f["rows"] if r["n"] is not None and start - around <= r["n"] <= end + around]


def code_context(repo_path: Path, path: str, start: int, end: int, around: int = 3) -> list:
    """Líneas del fichero alrededor del rango comentado, para verlas en la web
    sin depender de en qué commit esté el clon después."""
    try:
        lines = (repo_path / path).read_text(errors="replace").splitlines()
    except OSError:
        return []
    a, b = max(1, start - around), min(len(lines), end + around)
    return [{"n": n, "text": lines[n - 1], "hit": start <= n <= end} for n in range(a, b + 1)]


# ----------------------------------------------------------------- plantillas

def team_template_path(tid: str) -> Path:
    return PROMPTS_DIR / TEMPLATES[tid]["file"]


def own_template_path(tid: str) -> Path:
    return PROFILE_PROMPTS_DIR / TEMPLATES[tid]["file"]


def read_template(tid: str) -> str:
    """La plantilla que se usa de verdad: la copia personal si existe; si no, la del equipo."""
    own = own_template_path(tid)
    return (own if own.exists() else team_template_path(tid)).read_text()


def text_hash(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def load_template_bases() -> dict:
    with STATE_LOCK:
        return json.loads(TEMPLATE_BASE_FILE.read_text()) if TEMPLATE_BASE_FILE.exists() else {}


def save_template_base(tid: str, value) -> None:
    """Anota (o borra, con None) sobre qué versión de la plantilla del equipo se editó la copia."""
    with STATE_LOCK:
        bases = load_template_bases()
        if value is None:
            bases.pop(tid, None)
        else:
            bases[tid] = value
        if bases:
            PROFILE_PROMPTS_DIR.mkdir(parents=True, exist_ok=True)
            TEMPLATE_BASE_FILE.write_text(json.dumps(bases, indent=2, sort_keys=True) + "\n")
        elif TEMPLATE_BASE_FILE.exists():
            TEMPLATE_BASE_FILE.unlink()
        if PROFILE_PROMPTS_DIR.is_dir() and not any(PROFILE_PROMPTS_DIR.iterdir()):
            PROFILE_PROMPTS_DIR.rmdir()  # sin copias no hace falta la carpeta


def missing_placeholders(tid: str, content: str) -> list:
    """Marcadores {{...}} que la plantilla del equipo rellena y la copia ya no trae. El de las
    indicaciones extra no cuenta: si falta, la sección se añade al final."""
    team = set(PLACEHOLDER_RE.findall(team_template_path(tid).read_text()))
    return sorted(team - set(PLACEHOLDER_RE.findall(content)) - {EXTRA_SLOT})


def template_info(tid: str, bases=None) -> dict:
    t, own = TEMPLATES[tid], own_template_path(tid)
    base = (load_template_bases() if bases is None else bases).get(tid)
    overridden = own.exists()
    return {"id": tid, "file": t["file"], "kind": t["kind"], "label": t["label"], "desc": t["desc"],
            "overridden": overridden,
            # el equipo ha tocado su plantilla después de que hicieras tu copia: no te llega
            "team_changed": bool(overridden and base and base != text_hash(team_template_path(tid).read_text()))}


def list_templates() -> list:
    bases = load_template_bases()
    return [template_info(tid, bases) for tid in TEMPLATES]


def template_detail(tid: str) -> dict:
    content = read_template(tid)
    return {**template_info(tid), "content": content, "team": team_template_path(tid).read_text(),
            "warnings": missing_placeholders(tid, content) if TEMPLATES[tid]["kind"] == "md" else [],
            "own_path": str(own_template_path(tid))}


def validate_agreements(content: str) -> None:
    """El JSON de Code Agreements tiene que poder usarse tal cual; ValueError con el primer problema."""
    try:
        data = json.loads(content)
    except json.JSONDecodeError as err:
        raise ValueError(f"no es JSON válido: {err.msg} (línea {err.lineno})")
    items = data.get("agreements") if isinstance(data, dict) else None
    if not isinstance(items, list) or not items:
        raise ValueError("hace falta una lista `agreements` con al menos un acuerdo")
    seen = set()
    for i, a in enumerate(items, 1):
        if not isinstance(a, dict):
            raise ValueError(f"el acuerdo {i} no es un objeto")
        aid = a.get("id")
        if not isinstance(aid, str) or not re.fullmatch(r"[A-Za-z0-9._-]+", aid):
            raise ValueError(f"el acuerdo {i} no tiene un `id` válido (letras, números, punto, guion)")
        if aid in seen:
            raise ValueError(f"el id `{aid}` está repetido")
        seen.add(aid)
        for key in ("title", "rule"):
            if not isinstance(a.get(key), str) or not a[key].strip():
                raise ValueError(f"al acuerdo `{aid}` le falta `{key}`")
        if a.get("scope") not in (None, "front", "back"):
            raise ValueError(f"el `scope` de `{aid}` tiene que ser null, \"front\" o \"back\"")
        if a.get("anchor") is not None and not isinstance(a["anchor"], str):
            raise ValueError(f"el `anchor` de `{aid}` tiene que ser texto")


def save_template(tid: str, content: str) -> dict:
    """Guarda la copia personal de una plantilla. Si queda igual que la del equipo no hay nada
    que guardar y la copia se borra: se vuelve a seguir la del equipo."""
    content = str(content or "").replace("\r\n", "\n").strip()
    if not content:
        raise ValueError("la plantilla está vacía; para dejar de usar tu copia, vuelve a la del equipo")
    if TEMPLATES[tid]["kind"] == "json":
        validate_agreements(content)
    team = team_template_path(tid).read_text()
    if content == team.strip():
        return reset_template(tid)
    PROFILE_PROMPTS_DIR.mkdir(parents=True, exist_ok=True)
    own_template_path(tid).write_text(content + "\n")
    save_template_base(tid, text_hash(team))
    log(f"plantilla {TEMPLATES[tid]['file']}: copia personal guardada en {own_template_path(tid)}")
    return template_detail(tid)


def reset_template(tid: str) -> dict:
    """Borra la copia personal: vuelve a usarse la plantilla del equipo."""
    own = own_template_path(tid)
    if own.exists():
        own.unlink()
        log(f"plantilla {TEMPLATES[tid]['file']}: copia personal borrada, vuelve la del equipo")
    save_template_base(tid, None)
    return template_detail(tid)


def clean_notes(notes) -> str:
    """Las indicaciones extra de una revisión, recortadas; ValueError si se pasan de largo."""
    notes = str(notes or "").strip()
    if len(notes) > MAX_NOTES:
        raise ValueError(f"las indicaciones no pueden pasar de {MAX_NOTES} caracteres (van {len(notes)})")
    return notes


def extra_instructions(notes: str) -> str:
    """Sección del prompt con lo que quien pide la revisión quiere mirar con lupa en esta PR."""
    if not notes:
        return ""
    return (f"## Indicaciones de {reviewer_name()} para esta revisión\n\n"
            f"{reviewer_name()}, que es quien te pide la revisión, quiere que en esta PR mires con especial "
            "atención lo siguiente:\n\n"
            f"<indicaciones>\n{notes}\n</indicaciones>\n\n"
            "Es foco adicional, no un sustituto: revisa también todo lo demás, y las normas, lo que no haces y "
            "el formato de la respuesta siguen igual. Si después de mirarlo no hay nada que decir sobre ello, "
            "no fuerces un hallazgo.")


def fill_template(tid: str, repl: dict, notes: str = "") -> str:
    """La plantilla con sus marcadores sustituidos y, si las hay, las indicaciones extra en su
    sitio (al final, si la plantilla no trae el marcador)."""
    text = read_template(tid)
    has_slot = EXTRA_SLOT in text
    for k, v in repl.items():
        text = text.replace(k, v)
    extra = extra_instructions(notes)
    if has_slot and not extra:
        return text.replace(EXTRA_SLOT + "\n\n", "").replace(EXTRA_SLOT, "")
    if has_slot:
        return text.replace(EXTRA_SLOT, extra)
    return f"{text.rstrip()}\n\n{extra}\n" if extra else text


# ----------------------------------------------------------------- code agreements

def load_agreements() -> dict:
    """Acuerdos del equipo (code-agreements.json, o la copia personal), por id."""
    data = json.loads(read_template("agreements"))
    return {a["id"]: a for a in data["agreements"]}


def agreements_for(repo: str) -> list:
    """Los acuerdos que aplican a un repo: los generales más los de su ámbito (front/back)."""
    scope = (CONFIG.get("code_agreements") or {}).get("scope", {}).get(repo)
    return [a for a in load_agreements().values() if a["scope"] in (None, scope)]


def agreement_url(agreement: dict) -> str:
    base = (CONFIG.get("code_agreements") or {}).get("url", "")
    return f"{base}#{agreement['anchor']}" if agreement.get("anchor") else base


def render_agreements(repo: str) -> str:
    """Sección del prompt con los acuerdos aplicables al repo, con su id para citarlos."""
    lines = []
    for a in agreements_for(repo):
        lines.append(f"- `{a['id']}` · **{a['title']}**: {a['rule']}")
    return "\n".join(lines)


def attach_agreement(finding: dict) -> dict:
    """Si el hallazgo cita un acuerdo, deja el enlace a Notion al final del comentario
    (como hace el equipo) y la atribución en `rule`. El enlace lo pone UATU, no claude:
    así el anclaje es siempre el bueno."""
    aid = (finding.get("agreement") or "").strip()
    agreement = load_agreements().get(aid) if aid else None
    if aid and not agreement:
        log(f"  acuerdo desconocido '{aid}' en {finding['path']}:{finding['line']}, se publica sin enlace")
    if not agreement:
        return finding
    base = (CONFIG.get("code_agreements") or {}).get("url", "")
    body = finding["body"].rstrip()
    if base and base not in body:
        body = f"{body}\n{agreement_url(agreement)}"
    return {**finding, "body": body, "rule": f"Code Agreements › {agreement['title']}"}


# ----------------------------------------------------------------- claude

def render_prompt(pr: dict, head: str, diff_file: Path, delta_file: Path, mode: str, last_sha, notes: str = ""):
    if mode == "full":
        mode_expl = "Es la PR completa: primera revisión."
    else:
        mode_expl = (f"Son sólo los commits desde la última revisión (`{last_sha[:10]}..{head[:10]}`). "
                     "Lo anterior ya se comentó: no lo repitas, aunque sigas viéndolo en el diff completo.")
    body = (pr.get("body") or "").strip() or "(sin descripción)"
    repl = {
        "{{REPO}}": pr["repo"], "{{PR_NUMBER}}": str(pr["number"]), "{{PR_TITLE}}": pr["title"],
        "{{AUTHOR}}": pr["author"]["login"], "{{HEAD_REF}}": pr["headRefName"],
        "{{BASE_REF}}": pr["baseRefName"], "{{HEAD_SHA}}": head, "{{PR_BODY}}": body,
        "{{DIFF_FILE}}": str(diff_file), "{{DELTA_FILE}}": str(delta_file),
        "{{MODE_EXPLANATION}}": mode_expl, "{{MAX_FINDINGS}}": str(CONFIG["max_findings"]),
        "{{CODE_AGREEMENTS}}": render_agreements(pr["repo"]),
        "{{CODE_AGREEMENTS_URL}}": (CONFIG.get("code_agreements") or {}).get("url", ""),
        "{{REVIEWER_NAME}}": reviewer_name(), "{{VOICE}}": load_voice(),
    }
    return fill_template("review", repl, notes)


def claude_error(res) -> RuntimeError:
    """Error legible cuando `claude` sale con código != 0. Con `--output-format json` el motivo
    (modelo no disponible, presupuesto, etc.) viene en stdout, no en stderr."""
    detail = res.stderr.strip()
    if not detail:
        try:
            detail = str((json.loads(res.stdout) or {}).get("result") or "")
        except (ValueError, AttributeError):
            detail = res.stdout.strip()
    return RuntimeError(f"claude salió con {res.returncode}: {detail.strip()[:2000]}")


def run_claude(repo_path: Path, prompt: str, pr: dict, schema=None, tag: str = ""):
    """Devuelve (salida estructurada, metadatos de la ejecución). `schema` es el de la salida
    (por defecto el de una review); `tag` distingue los artefactos en state/work/."""
    ccfg = CONFIG["claude"]
    cmd = [
        "claude", "-p", prompt,
        "--output-format", "json",
        "--json-schema", json.dumps(with_agreement_ids(schema or FINDINGS_SCHEMA)),
        "--permission-mode", "dontAsk",
        "--allowedTools", "Read", "Grep", "Glob",
        "Bash(git diff:*)", "Bash(git log:*)", "Bash(git show:*)", "Bash(git blame:*)",
        "Bash(ls:*)", "Bash(cat:*)", "Bash(wc:*)",
        "--disallowedTools", "Edit", "Write", "MultiEdit", "NotebookEdit", "WebFetch", "WebSearch", "Agent",
        "--add-dir", str(WORK_DIR),
        "--strict-mcp-config",
        "--no-session-persistence",
        "--max-turns", str(ccfg["max_turns"]),
        "--max-budget-usd", str(ccfg["max_budget_usd"]),
    ]
    if ccfg.get("model"):
        cmd += ["--model", ccfg["model"]]
    log(f"  claude revisando {pr['repo']}#{pr['number']} ...")
    res = subprocess.run(cmd, cwd=repo_path, text=True, capture_output=True)
    raw_path = WORK_DIR / f"{pr['repo']}-{pr['number']}{tag}-claude.json"
    raw_path.write_text(res.stdout)
    if res.returncode != 0:
        raise claude_error(res)
    data = json.loads(res.stdout)
    if data.get("is_error"):
        raise RuntimeError(f"claude devolvió error: {data.get('result')}")
    out = data.get("structured_output")
    if out is None:
        out = json.loads(data.get("result") or "{}")
    meta = {
        "turns": data.get("num_turns"),
        "cost_usd": round(data.get("total_cost_usd", 0) or 0, 2),
        "raw_findings": len(out.get("findings", [])),
        "model": ccfg.get("model"),
    }
    log(f"  claude terminó: {meta['raw_findings']} hallazgos brutos, "
        f"{meta['turns']} turnos, {meta['cost_usd']:.2f} USD")
    return out, meta


# ----------------------------------------------------------------- hallazgos

def validate_findings(findings: list, commentable: dict) -> list:
    valid = []
    for f in findings:
        path = f["path"]
        lines = commentable.get(path)
        if not lines:
            log(f"  descartado: {path} no está en el diff a comentar")
            continue
        line, start = int(f["line"]), int(f["start_line"])
        if line not in lines:
            near = [l for l in lines if abs(l - line) <= 3]
            if not near:
                log(f"  descartado: {path}:{line} fuera del diff")
                continue
            line = min(near, key=lambda l: abs(l - line))
        if start >= line or any(l not in lines for l in range(start, line)):
            start = line
        valid.append({**f, "line": line, "start_line": start})
    valid.sort(key=lambda f: (SEVERITY_ORDER.get(f["severity"], 9), f["path"], f["line"]))
    return valid[: CONFIG["max_findings"]]


def build_payload(draft: dict) -> dict:
    """Lo que se manda a GitHub, a partir del borrador (ya editado o no)."""
    comments = []
    for c in enabled_comments(draft):
        item = {"path": c["path"], "line": c["line"], "side": "RIGHT", "body": c["body"].strip()}
        if c["start_line"] < c["line"]:
            item["start_line"] = c["start_line"]
            item["start_side"] = "RIGHT"
        comments.append(item)
    body = "\n\n".join(t for t in [praise_text(draft), (draft.get("summary") or "").strip()] if t)
    if CONFIG.get("visible_signature"):
        scope = ("PR completa" if draft["mode"] == "full"
                 else f"commits `{draft['last_sha'][:10]}..{draft['head'][:10]}`")
        body += f"\n\n_{CONFIG['visible_signature']} · {scope}_"
    # El marcador es invisible en GitHub y es lo que permite saber hasta qué commit se revisó.
    body = (body + "\n" if body else "") + f"<!-- uatu sha={draft['head']} -->"
    return {"commit_id": draft["head"], "event": "COMMENT", "body": body, "comments": comments}


def print_draft(draft: dict) -> None:
    """Enseña un borrador por consola, con el código señalado."""
    sep = "=" * 72
    print(f"\n{sep}\n{draft['repo']}#{draft['number']} · {draft['title']}\n{draft['url']}\n{sep}")
    ex = draft.get("explanation") or {}
    if ex.get("what"):
        print(f"\nQUÉ HACE (interno, no se publica)\n{ex['what']}")
        for line in ex.get("changes") or []:
            print(f"  - {line}")
        if ex.get("unmentioned"):
            print("  Lo que la descripción no cuenta:")
            for line in ex["unmentioned"]:
                print(f"  - {line}")
        if ex.get("since_last"):
            print(f"  Desde la última revisión: {ex['since_last']}")
    if praise_text(draft):
        print(f"\nELOGIO\n{praise_text(draft)}")
    elif (draft.get("praise") or {}).get("body"):
        print(f"\n(elogio propuesto, no incluido por {draft['praise']['gate']}: {draft['praise']['body']})")
    if draft.get("summary"):
        print(f"\nRESUMEN\n{draft['summary']}")
    for c in enabled_comments(draft):
        start, end = c["start_line"], c["line"]
        rng = f"{start}-{end}" if start != end else str(end)
        print(f"\n{c['path']}:{rng}")
        print("```")
        for row in c.get("context") or [{"n": 0, "text": "(sin contexto)", "hit": False}]:
            mark = ">" if row["hit"] else " "
            print(f"{mark}{row['n']:>5}  {row['text']}")
        print("```")
        print(f"====\n{c['body'].strip()}\n====")
    print(f"\n{len(enabled_comments(draft))} comentarios · borrador {draft['status']}\n")


def post_review(repo: str, number: int, payload: dict) -> None:
    sh(["gh", "api", "-X", "POST", f"repos/{ORG}/{repo}/pulls/{number}/reviews",
        "--input", "-"], input_text=json.dumps(payload))


# ----------------------------------------------------------------- flujo por PR

def make_draft(pr: dict, force_full: bool = False, notes: str = "") -> dict:
    """Revisa la PR con claude y guarda el borrador. No publica ni toca el estado. `notes` son
    las indicaciones extra de quien la pide: van al prompt y se guardan en el borrador."""
    notes = clean_notes(notes)
    repo, number, head = pr["repo"], pr["number"], pr["headRefOid"]
    key = state_key(repo, number)
    last_sha = None if force_full else last_reviewed_sha(repo, number, load_state())
    if last_sha == head:
        raise Skip(f"sin cambios desde la última revisión ({head[:10]})")

    STATE_DIR.mkdir(exist_ok=True)
    # Un clon por repo: dos revisiones del mismo repo no pueden solaparse.
    with open(STATE_DIR / f"{repo}.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        repo_path = ensure_clone(repo)
        merge_base = prepare_checkout(repo_path, pr)
        full_diff = git_diff(repo_path, merge_base, head)

        mode = "full"
        if last_sha and is_ancestor(repo_path, last_sha, head):
            mode, delta_diff = "delta", git_diff(repo_path, last_sha, head)
        else:
            if last_sha:
                log(f"{key}: la rama se reescribió (force-push), revisión completa")
            delta_diff = full_diff

        changed = count_changed_lines(delta_diff)
        if changed > CONFIG["max_changed_lines"]:
            raise Skip(f"{changed} líneas cambiadas > tope {CONFIG['max_changed_lines']}")

        WORK_DIR.mkdir(parents=True, exist_ok=True)
        diff_file = WORK_DIR / f"{repo}-{number}-full.diff"
        delta_file = WORK_DIR / f"{repo}-{number}-delta.diff"
        diff_file.write_text(full_diff)
        delta_file.write_text(delta_diff)

        log(f"{key}: revisión {mode}, {changed} líneas, '{pr['title']}' por {pr['author']['login']}"
            + (" · con indicaciones" if notes else ""))
        prompt = render_prompt(pr, head, diff_file, delta_file, mode, last_sha, notes)
        result, meta = run_claude(repo_path, prompt, pr)

        # Los comentarios sólo pueden caer en líneas del diff de la PR; en delta,
        # además, sólo en las del delta.
        findings = validate_findings(result.get("findings", []), commentable_lines(delta_diff))
        findings = [attach_agreement(f) for f in findings]
        comments = [{
            "path": f["path"], "start_line": f["start_line"], "line": f["line"],
            "severity": f["severity"], "rule": f["rule"], "body": f["body"].strip(),
            "agreement": (f.get("agreement") or "") or None,
            "enabled": True,
            "context": code_context(repo_path, f["path"], f["start_line"], f["line"]),
        } for f in findings]

    draft = {
        "repo": repo, "number": number, "title": pr["title"], "author": pr["author"]["login"],
        "url": pr["url"], "head": head, "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
        "mode": mode, "last_sha": last_sha, "lines_changed": changed,
        "created_at": now(), "status": "pending", "notes": notes or None,
        "summary": (result.get("summary") or "").strip(),
        "explanation": clean_explanation(result.get("explanation")),
        "praise": None,
        "comments": comments, "claude": meta,
    }
    praise = (result.get("praise") or "").strip()
    if praise:
        gate = praise_gate(pr["author"]["login"])
        draft["praise"] = {"body": praise, "enabled": gate == "ok", "gate": gate}
        log(f"{key}: elogio propuesto ({'incluido' if gate == 'ok' else 'apartado por ' + gate})")
    carry_own_comments(draft)
    save_draft(draft)
    log(f"{key}: borrador listo con {len(comments)} comentarios (sin publicar)")
    return draft


# ----------------------------------------------------------------- comentarios propios

def carry_own_comments(draft: dict) -> None:
    """Si había un borrador pendiente para el mismo commit, sus comentarios propios pasan al nuevo:
    «Revisar de nuevo» sobre un borrador manual o con comentarios míos no los pierde."""
    old = load_draft(draft["repo"], draft["number"])
    if not old or old["status"] != "pending" or old["head"] != draft["head"]:
        return
    mine = [c for c in old["comments"] if c.get("source") == "me"]
    if mine:
        draft["comments"].extend(mine)
        log(f"{state_key(draft['repo'], draft['number'])}: arrastrados {len(mine)} comentarios propios del borrador anterior")


def new_manual_draft(pr: dict) -> dict:
    """Borrador vacío, sin Claude: para revisar el código a mano y publicar los comentarios propios."""
    draft = {
        "repo": pr["repo"], "number": pr["number"], "title": pr["title"], "author": pr["author"]["login"],
        "url": pr["url"], "head": pr["headRefOid"], "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
        "mode": "full", "last_sha": None, "lines_changed": pr["additions"] + pr["deletions"],
        "created_at": now(), "status": "pending", "summary": "", "explanation": {}, "praise": None,
        "comments": [], "claude": None,
    }
    save_draft(draft)
    log(f"{state_key(pr['repo'], pr['number'])}: borrador manual creado (sin Claude)")
    return draft


def add_own_comment(draft: dict, diff: str, path: str, start_line: int, line: int, body: str) -> dict:
    """Añade un comentario mío al borrador. Sólo en líneas que GitHub acepta (añadidas o de contexto
    del diff de la PR en el commit del borrador); si no, ValueError."""
    if draft["status"] != "pending":
        raise ValueError(f"el borrador ya está {draft['status']}")
    body = body.strip()
    if not body:
        raise ValueError("el comentario está vacío")
    lines = commentable_lines(diff).get(path)
    if not lines:
        raise ValueError(f"{path} no está en el diff de la PR")
    start_line = min(start_line or line, line)
    bad = [l for l in range(start_line, line + 1) if l not in lines]
    if bad:
        raise ValueError(f"{path}:{bad[0]} no es una línea añadida ni de contexto; GitHub no admite comentarios ahí")
    draft["comments"].append({
        "path": path, "start_line": start_line, "line": line, "severity": None, "rule": None,
        "body": body, "agreement": None, "enabled": True, "source": "me",
        "context": diff_context(parse_diff(diff), path, start_line, line),
    })
    save_draft(draft)
    return draft


def remove_own_comment(draft: dict, index: int) -> dict:
    if draft["status"] != "pending":
        raise ValueError(f"el borrador ya está {draft['status']}")
    if not 0 <= index < len(draft["comments"]) or draft["comments"][index].get("source") != "me":
        raise ValueError("sólo se pueden quitar los comentarios propios; los de UATU se desmarcan")
    del draft["comments"][index]
    save_draft(draft)
    return draft


def publish_draft(draft: dict) -> dict:
    """Publica el borrador tal como está (con las ediciones) y marca la PR como revisada."""
    if draft["status"] != "pending":
        raise ValueError(f"el borrador ya está {draft['status']}")
    payload = build_payload(draft)
    if not payload["comments"] and not praise_text(draft) and not (draft.get("summary") or "").strip():
        raise ValueError("no hay nada que publicar: descarta el borrador o deja algún comentario")
    key = state_key(draft["repo"], draft["number"])
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    (WORK_DIR / f"{draft['repo']}-{draft['number']}-payload.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False))
    post_review(draft["repo"], draft["number"], payload)
    n = len(payload["comments"])
    update_state(key, {"sha": draft["head"], "at": now(), "status": "reviewed",
                       "findings": n, "mode": draft["mode"]})
    if praise_text(draft):
        record_praise(draft["author"])
    draft.update({"status": "published", "published_at": now(), "published_comments": n})
    save_draft(draft)
    log(f"{key}: publicados {n} comentarios{' + elogio' if praise_text(draft) else ''} en {draft['url']}")
    return draft


def discard_draft(draft: dict) -> dict:
    """No publica nada y da la PR por revisada hasta el commit del borrador."""
    if draft["status"] != "pending":
        raise ValueError(f"el borrador ya está {draft['status']}")
    key = state_key(draft["repo"], draft["number"])
    update_state(key, {"sha": draft["head"], "at": now(), "status": "discarded",
                       "findings": 0, "mode": draft["mode"]})
    draft.update({"status": "discarded", "discarded_at": now()})
    save_draft(draft)
    log(f"{key}: borrador descartado, nada publicado")
    return draft


def pending_rows(rows: list) -> list:
    """PRs que necesitan revisión y no tienen ya un borrador pendiente para su head."""
    out = []
    for r in rows:
        if r["status"] == "al-dia":
            continue
        d = r["draft"]
        if d and d["status"] == "pending" and not d["stale"]:
            continue
        out.append(r)
    return out


# ----------------------------------------------------------------- mis PRs: revisión para un agente

def self_path(repo: str, number: int) -> Path:
    return SELF_DIR / f"{repo}-{number}.json"


def load_self(repo: str, number: int):
    p = self_path(repo, number)
    return json.loads(p.read_text()) if p.exists() else None


def save_self(review: dict) -> None:
    SELF_DIR.mkdir(parents=True, exist_ok=True)
    self_path(review["repo"], review["number"]).write_text(json.dumps(review, indent=2, ensure_ascii=False))


def enabled_self_findings(review: dict) -> list:
    return [f for f in review["findings"] if f.get("enabled", True)]


def self_summary(review: dict, head: str) -> dict:
    """Lo que la lista de mis PRs necesita saber de su última revisión."""
    enabled = enabled_self_findings(review)
    return {
        "created_at": review["created_at"], "head": review["head"], "stale": review["head"] != head,
        "findings": len(enabled), "total": len(review["findings"]), "general": len(review.get("general") or []),
        "by_severity": {s: sum(1 for f in enabled if f["severity"] == s) for s in SEVERITY_ORDER},
        "cost_usd": (review.get("claude") or {}).get("cost_usd"), "overview": review.get("overview", ""),
    }


def my_overview() -> tuple:
    """Mis PRs abiertas en cada repo, en dos listas: las que están en borrador, con su revisión
    propia si la hay, y las ya publicadas, con lo que me han dicho en ellas."""
    seen = load_seen()
    drafts, published = [], []
    for repo in CONFIG["repos"]:
        mine = [pr for pr in list_open(repo) if pr["author"]["login"] == ME]
        try:
            convs = fetch_own_conversations(repo, [p["number"] for p in mine if not p["isDraft"]])
        except Exception as exc:  # noqa: BLE001 — la lista sigue valiendo sin esta capa
            log(f"{repo}: no se pudo leer los comentarios de tus PRs: {str(exc).strip().splitlines()[-1][:300]}")
            convs = {}
        for pr in mine:
            key = state_key(repo, pr["number"])
            row = {
                "key": key, "repo": repo, "number": pr["number"], "title": pr["title"],
                "url": pr["url"], "head": pr["headRefOid"], "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
                "updated_at": pr["updatedAt"], "additions": pr["additions"], "deletions": pr["deletions"],
            }
            if pr["isDraft"]:
                review = load_self(repo, pr["number"])
                drafts.append({**row, "review": self_summary(review, pr["headRefOid"]) if review else None})
            else:
                conv = convs.get(pr["number"])
                published.append({**row, "activity": own_summary(conv, key, seen) if conv else None})
    return drafts, published


def render_self_prompt(pr: dict, head: str, diff_file: Path, notes: str = "") -> str:
    body = (pr.get("body") or "").strip() or "(sin descripción)"
    repl = {
        "{{REPO}}": pr["repo"], "{{PR_NUMBER}}": str(pr["number"]), "{{PR_TITLE}}": pr["title"],
        "{{AUTHOR}}": pr["author"]["login"], "{{HEAD_REF}}": pr["headRefName"],
        "{{BASE_REF}}": pr["baseRefName"], "{{HEAD_SHA}}": head, "{{PR_BODY}}": body,
        "{{DIFF_FILE}}": str(diff_file), "{{CODE_AGREEMENTS}}": render_agreements(pr["repo"]),
        "{{CODE_AGREEMENTS_URL}}": (CONFIG.get("code_agreements") or {}).get("url", ""),
        "{{REVIEWER_NAME}}": reviewer_name(),
    }
    return fill_template("self", repl, notes)


def with_agreement(finding: dict) -> dict:
    """Si el hallazgo cita un Code Agreement, la atribución y el enlace a Notion, para el texto."""
    aid = (finding.get("agreement") or "").strip()
    agreement = load_agreements().get(aid) if aid else None
    if aid and not agreement:
        log(f"  acuerdo desconocido '{aid}' en {finding['path']}:{finding['line']}")
    if not agreement:
        return {**finding, "agreement": aid or None, "agreement_url": None}
    return {**finding, "agreement": aid, "agreement_url": agreement_url(agreement),
            "rule": f"Code Agreements › {agreement['title']}"}


def self_review(pr: dict, notes: str = "") -> dict:
    """Revisa una PR mía (completa, siempre) con claude y guarda el resultado en state/self/.
    No toca GitHub ni el estado de las revisiones del equipo. `notes`: indicaciones extra."""
    notes = clean_notes(notes)
    repo, number, head = pr["repo"], pr["number"], pr["headRefOid"]
    key = state_key(repo, number)
    STATE_DIR.mkdir(exist_ok=True)
    with open(STATE_DIR / f"{repo}.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        repo_path = ensure_clone(repo)
        merge_base = prepare_checkout(repo_path, pr)
        full_diff = git_diff(repo_path, merge_base, head)
        changed = count_changed_lines(full_diff)
        if changed > CONFIG["max_changed_lines"]:
            raise Skip(f"{changed} líneas cambiadas > tope {CONFIG['max_changed_lines']}")
        WORK_DIR.mkdir(parents=True, exist_ok=True)
        diff_file = WORK_DIR / f"{repo}-{number}-self-full.diff"
        diff_file.write_text(full_diff)
        log(f"{key}: revisión propia, {changed} líneas, '{pr['title']}'" + (" · con indicaciones" if notes else ""))
        result, meta = run_claude(repo_path, render_self_prompt(pr, head, diff_file, notes), pr, SELF_SCHEMA, "-self")
        in_diff = commentable_lines(full_diff)
        findings = []
        for f in result.get("findings", []):
            if f["path"] not in in_diff:
                log(f"  fuera del diff (se mantiene): {f['path']}:{f['line']}")
            start, line = int(f["start_line"]), int(f["line"])
            if start > line:
                start = line
            findings.append({**with_agreement(f), "start_line": start, "line": line,
                             "title": f["title"].strip(), "problem": f["problem"].strip(), "fix": f["fix"].strip(),
                             "enabled": True, "context": code_context(repo_path, f["path"], start, line)})
    findings.sort(key=lambda f: (SEVERITY_ORDER.get(f["severity"], 9), f["path"], f["line"]))
    review = {
        "repo": repo, "number": number, "title": pr["title"], "author": pr["author"]["login"],
        "url": pr["url"], "head": head, "head_ref": pr["headRefName"], "base_ref": pr["baseRefName"],
        "lines_changed": changed, "created_at": now(), "notes": notes or None,
        "overview": (result.get("overview") or "").strip(),
        "general": [str(g).strip() for g in (result.get("general") or []) if str(g).strip()],
        "findings": findings, "claude": meta,
    }
    save_self(review)
    log(f"{key}: revisión propia lista con {len(findings)} puntos y {len(review['general'])} generales")
    return review


def agent_text(review: dict) -> str:
    """El texto para el agente que va a arreglar la PR: contexto, cada punto activo como orden de
    trabajo (dónde, qué pasa, qué hacer, norma) y lo general. Markdown plano, sin nada de UATU."""
    findings = enabled_self_findings(review)
    general = review.get("general") or []
    url = (CONFIG.get("code_agreements") or {}).get("url", "")
    out = [f"# Arreglos para {ORG}/{review['repo']}#{review['number']} · {review['title']}", "",
           f"Rama `{review['head_ref']}` (sobre `{review['base_ref']}`), revisada en el commit "
           f"`{review['head'][:10]}`. Trabaja sobre esa rama, en este mismo repositorio."]
    if review.get("overview"):
        out += ["", f"Qué hace la PR: {review['overview']}"]
    out += ["", "Antes de tocar nada lee `AGENTS.md`, `CLAUDE.md` y las reglas de `.claude/rules` que casen con "
            "los ficheros que vayas a cambiar" + (f", y ten a mano los Code Agreements del equipo: {url}" if url else "")
            + ". Lee el código alrededor de cada punto antes de cambiarlo. Si al leerlo algo de lo que sigue no se "
            "sostiene, dilo en lugar de forzarlo.", ""]
    if findings:
        out += [f"## Puntos que arreglar · {len(findings)}", ""]
        for i, f in enumerate(findings, 1):
            rng = f"{f['start_line']}-{f['line']}" if f["start_line"] < f["line"] else str(f["line"])
            out += [f"### {i}. [{f['severity']}] {f['title']}", "", f"`{f['path']}:{rng}`", "",
                    f"Qué pasa: {f['problem']}", "", f"Qué hacer: {f['fix']}"]
            if f.get("rule") and f["rule"] != "bug":
                out += ["", f"Norma: {f['rule']}" + (f" · {f['agreement_url']}" if f.get("agreement_url") else "")]
            out += [""]
    if general:
        out += ["## Además", ""] + [f"- {g}" for g in general] + [""]
    if not findings and not general:
        out += ["No hay nada que arreglar: la revisión no encontró puntos pendientes.", ""]
    out += ["## Al terminar", "",
            "Cuenta qué has cambiado, punto por punto, y qué has dejado sin tocar y por qué. "
            "No hagas commit: deja los cambios en el árbol de trabajo para revisarlos."]
    return "\n".join(out).strip() + "\n"


def with_text(review: dict) -> dict:
    return {**review, "text": agent_text(review)}


# ----------------------------------------------------------------- setup

def check(name: str, ok, detail: str) -> dict:
    return {"name": name, "ok": bool(ok), "detail": detail}


def gh_user():
    """Login y nombre de pila de la sesión de gh, o None si no hay sesión."""
    try:
        u = gh_json(["api", "user"])
        return {"login": u["login"], "name": (u.get("name") or "").split(" ")[0]}
    except Exception:  # noqa: BLE001
        return None


def run_checks() -> list:
    """Lo que hace falta en el Mac de quien ejecuta: python, gh con sesión y claude."""
    checks = [check("python3", sys.version_info >= (3, 9), platform.python_version())]
    if not shutil.which("gh"):
        checks.append(check("gh", False, "no está en el PATH: brew install gh"))
    else:
        user = gh_user()
        checks.append(check("gh", user, f"sesión de {user['login']}" if user else "sin sesión: gh auth login"))
    if not shutil.which("claude"):
        checks.append(check("claude", False, "no está en el PATH: instala Claude Code"))
    else:
        res = subprocess.run(["claude", "--version"], text=True, capture_output=True)
        checks.append(check("claude", res.returncode == 0, (res.stdout or res.stderr).strip()[:80]))
    return checks


def check_repo_access(repo: str) -> dict:
    """Acceso SSH al repo, que es lo que usa el clon."""
    try:
        res = subprocess.run(["git", "ls-remote", f"git@github.com:{ORG}/{repo}.git", "HEAD"],
                             text=True, capture_output=True, timeout=30)
    except subprocess.TimeoutExpired:
        return check(repo, False, "sin respuesta en 30 s")
    if res.returncode == 0:
        return check(repo, True, "acceso SSH ok")
    err = [l.strip() for l in res.stderr.splitlines() if l.strip()]
    first = next((l for l in err if l.startswith(("ERROR", "fatal"))), err[0] if err else "sin acceso")
    return check(repo, False, first[:160])


def list_org_repos() -> list:
    repos = gh_json(["repo", "list", ORG, "--limit", "200", "--json", "name,isArchived"]) or []
    return sorted(r["name"] for r in repos if not r.get("isArchived"))


def fetch_my_comments(me=None, repos=None, limit: int = 150) -> list:
    """Mis comentarios recientes en PRs de los repos: inline (sobre código) y de conversación
    (donde suelen caer los elogios). Es la materia prima para destilar la voz. Los que ya publicó
    UATU también entran: son la misma voz."""
    me, repos = me or ME, repos or CONFIG["repos"]
    quota = max(30, limit // max(1, len(repos)))
    out, seen = [], set()

    def keep(body):
        b = (body or "").strip()
        if not b or len(b) > 600 or MARKER_RE.search(b):
            return None
        if len(re.sub(r"https?://\S+", "", b).strip()) < 4:  # sólo un enlace
            return None
        return b

    for repo in repos:
        got = 0
        for endpoint, pages in ((f"repos/{ORG}/{repo}/pulls/comments", 5),
                                (f"repos/{ORG}/{repo}/issues/comments", 2)):
            for page in range(1, pages + 1):
                items = gh_json(["api", f"{endpoint}?sort=created&direction=desc&per_page=100&page={page}"]) or []
                for it in items:
                    if (it.get("user") or {}).get("login") != me:
                        continue
                    body = keep(it.get("body"))
                    if not body or body in seen:
                        continue
                    seen.add(body)
                    got += 1
                    out.append({"repo": repo, "kind": "inline" if "pull_request_review_id" in it else "conversation",
                                "path": it.get("path"), "body": body, "at": it.get("created_at")})
                if len(items) < 100 or got >= quota:
                    break
            if got >= quota:
                break
    log(f"voz: {len(out)} comentarios de {me} en {', '.join(repos)}")
    return out


def run_claude_text(prompt: str, label: str):
    """`claude -p` sin herramientas ni contexto de repo: para redactar, no para revisar.
    Devuelve (texto, metadatos)."""
    ccfg = CONFIG["claude"]
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    cmd = ["claude", "-p", prompt, "--output-format", "json", "--tools", "",
           "--permission-mode", "dontAsk", "--strict-mcp-config", "--no-session-persistence",
           "--max-turns", "2", "--max-budget-usd", str(ccfg["max_budget_usd"])]
    if ccfg.get("model"):
        cmd += ["--model", ccfg["model"]]
    log(f"  claude redactando {label} ...")
    res = subprocess.run(cmd, cwd=WORK_DIR, text=True, capture_output=True)
    if res.returncode != 0:
        raise claude_error(res)
    data = json.loads(res.stdout)
    if data.get("is_error"):
        raise RuntimeError(f"claude devolvió error: {data.get('result')}")
    text = (data.get("result") or "").strip()
    text = re.sub(r"^```[a-zA-Z]*\n|\n```$", "", text).strip()
    meta = {"turns": data.get("num_turns"), "cost_usd": round(data.get("total_cost_usd", 0) or 0, 2),
            "model": ccfg.get("model")}
    log(f"  claude terminó {label}: {meta['cost_usd']:.2f} USD")
    return text, meta


def import_voice(me=None, name=None, repos=None) -> dict:
    """Destila la voz del historial de GitHub. Devuelve el markdown propuesto, sin guardarlo:
    lo revisa la persona y lo guarda desde Setup (o `setup --import-voice`)."""
    me = me or ME
    comments = fetch_my_comments(me, repos)
    prompt = (read_template("voice-import")
              .replace("{{REVIEWER_NAME}}", name or reviewer_name()).replace("{{ME}}", me or "")
              .replace("{{VOICE_EXAMPLE}}", VOICE_EXAMPLE_FILE.read_text().strip())
              .replace("{{COMMENTS}}", json.dumps(comments, ensure_ascii=False, indent=1)))
    text, meta = run_claude_text(prompt, f"la voz de {me}")
    return {"voice": text, "comments": len(comments), **meta}


def preview_voice(voice: str, name=None) -> dict:
    """Cuatro hallazgos fijos redactados con esa voz: para probar el tono sin una revisión real."""
    prompt = (read_template("voice-preview")
              .replace("{{REVIEWER_NAME}}", name or reviewer_name()).replace("{{VOICE}}", voice.strip()))
    text, meta = run_claude_text(prompt, "la prueba de voz")
    return {"preview": text, **meta}


def clean_profile(raw: dict) -> dict:
    """Normaliza y valida lo que llega de Setup. Devuelve el perfil a guardar, sólo con lo que
    difiere de los defaults del equipo: quien no toca un ajuste sigue los cambios de config.json.
    Lanza ValueError con el primer problema."""
    d = load_defaults()
    out = {}
    me = str(raw.get("me") or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})", me):
        raise ValueError("usuario de GitHub inválido")
    out["me"] = me
    out["name"] = str(raw.get("name") or "").strip() or me

    def number(value, kind, key, lo=None, hi=None):
        try:
            v = kind(value)
        except (TypeError, ValueError):
            raise ValueError(f"{key} debe ser un número")
        if (lo is not None and v < lo) or (hi is not None and v > hi):
            raise ValueError(f"{key} fuera de rango")
        return v

    def given(value):
        return value not in (None, "")

    if "repos" in raw:
        repos = [str(r).strip() for r in (raw.get("repos") or []) if str(r).strip()]
        if not repos:
            raise ValueError("elige al menos un repo")
        if repos != d.get("repos"):
            out["repos"] = repos
    if "exclude_authors" in raw:
        ex = [str(a).strip() for a in (raw.get("exclude_authors") or []) if str(a).strip()]
        if ex != d.get("exclude_authors"):
            out["exclude_authors"] = ex
    if "visible_signature" in raw:
        sig = str(raw.get("visible_signature") or "").strip() or None
        if sig != d.get("visible_signature"):
            out["visible_signature"] = sig
    for key in ("max_prs_per_run", "max_changed_lines", "max_findings"):
        if given(raw.get(key)):
            v = number(raw[key], int, key, lo=1)
            if v != d.get(key):
                out[key] = v
    praise, pr = raw.get("praise") or {}, {}
    if given(praise.get("rate")):
        v = number(praise["rate"], float, "praise.rate", lo=0, hi=1)
        if v != d["praise"]["rate"]:
            pr["rate"] = v
    if given(praise.get("cooldown_days")):
        v = number(praise["cooldown_days"], int, "praise.cooldown_days", lo=0)
        if v != d["praise"]["cooldown_days"]:
            pr["cooldown_days"] = v
    if pr:
        out["praise"] = pr
    claude, cl = raw.get("claude") or {}, {}
    model = str(claude.get("model") or "").strip()
    if model and model != d["claude"]["model"]:
        cl["model"] = model
    if given(claude.get("max_turns")):
        v = number(claude["max_turns"], int, "claude.max_turns", lo=1)
        if v != d["claude"]["max_turns"]:
            cl["max_turns"] = v
    if given(claude.get("max_budget_usd")):
        v = number(claude["max_budget_usd"], float, "claude.max_budget_usd", lo=0.1)
        if v != d["claude"]["max_budget_usd"]:
            cl["max_budget_usd"] = v
    if cl:
        out["claude"] = cl
    scope = (raw.get("code_agreements") or {}).get("scope")
    if isinstance(scope, dict):
        default_scope = (d.get("code_agreements") or {}).get("scope") or {}
        changed = {}
        for repo, val in scope.items():
            val = val or None
            if val not in (None, "front", "back"):
                raise ValueError(f"ámbito inválido para {repo}")
            if default_scope.get(repo) != val:
                changed[repo] = val
        if changed:
            out["code_agreements"] = {"scope": changed}
    return out


def save_profile(profile: dict, voice=None) -> None:
    """Escribe profile/config.json (ya limpio) y, si se pasa, profile/voice.md; recarga la config.
    Una voz vacía borra el fichero: sin voz no se revisa."""
    PROFILE_DIR.mkdir(exist_ok=True)
    PROFILE_FILE.write_text(json.dumps(profile, indent=2, ensure_ascii=False) + "\n")
    if voice is not None:
        if voice.strip():
            VOICE_FILE.write_text(voice.strip() + "\n")
        elif VOICE_FILE.exists():
            VOICE_FILE.unlink()
    reload_config()
    log(f"perfil guardado: {profile['me']} ({profile['name']}), voz {'sí' if VOICE_FILE.exists() else 'NO'}")


def setup_snapshot() -> dict:
    """Lo que la vista Setup necesita: defaults, perfil, config efectiva, voz y ejemplo."""
    missing = []
    if not CONFIG.get("me"):
        missing.append("usuario")
    if not CONFIG.get("repos"):
        missing.append("repos")
    if not VOICE_FILE.exists():
        missing.append("voz")
    return {"ready": is_ready(), "missing": missing, "defaults": load_defaults(), "profile": load_profile(),
            "effective": CONFIG, "voice": load_voice(), "voice_example": VOICE_EXAMPLE_FILE.read_text(),
            "profile_dir": str(PROFILE_DIR)}


# ----------------------------------------------------------------- comandos

def cmd_run(args) -> None:
    rows = overview()
    if args.repo:
        rows = [r for r in rows if r["repo"] == args.repo]
    todo = pending_rows(rows)
    budget = args.max or CONFIG["max_prs_per_run"]
    log(f"run: {len(rows)} candidatas, {len(todo)} por revisar; tope {budget}")
    done = 0
    for r in todo[:budget]:
        try:
            make_draft(get_pr(r["repo"], r["number"]))
            done += 1
        except Skip as skip:
            log(f"{r['key']}: se salta, {skip}")
        except Exception as exc:  # una PR rota no para el resto
            log(f"{r['key']}: ERROR {exc}")
    log(f"run terminado: {done} borradores nuevos. Revísalos en la web o con `publish`")


def cmd_review(args) -> None:
    try:
        draft = make_draft(get_pr(args.repo, args.pr), force_full=args.full, notes=args.notes or "")
    except ValueError as err:
        sys.exit(f"{args.repo}#{args.pr}: {err}")
    except Skip as skip:
        log(f"{args.repo}#{args.pr}: se salta, {skip}")
        return
    print_draft(draft)
    if args.publish:
        publish_draft(draft)


def cmd_publish(args) -> None:
    draft = load_draft(args.repo, args.pr)
    if not draft:
        sys.exit(f"no hay borrador para {args.repo}#{args.pr}")
    print_draft(draft)
    publish_draft(draft)


def cmd_approve(args) -> None:
    try:
        res = approve_pr(args.repo, args.pr, args.message or "", args.discard_draft)
    except ValueError as err:
        sys.exit(f"{args.repo}#{args.pr}: no se aprueba, {err}")
    print(f"{res['key']} aprobada en {res['sha'][:10]}" + (" (borrador descartado sin publicar)" if res["discarded_draft"] else ""))


def reactions_text(msg: dict) -> str:
    """«  👍 2 🎉 1» al final de un mensaje; vacío si nadie ha reaccionado."""
    rs = msg.get("reactions") or []
    return ("  " + " ".join(f"{r['emoji']} {r['count']}" for r in rs)) if rs else ""


def cmd_replies(args) -> None:
    """Enseña por consola los hilos de mis comentarios con sus respuestas."""
    conv = get_conversation(args.repo, args.pr)
    print(f"{conv['key']} · {conv['title']}\n{conv['url']}")
    if conv["approval"]:
        print(f"aprobada por {ME} el {conv['approval']['at']} en {(conv['approval']['sha'] or '')[:10]}")
    for t in conv["threads"]:
        flags = " ".join(f for f, on in (("resuelto", t["resolved"]), ("obsoleto", t["outdated"]),
                                         ("por contestar", t["awaiting_me"])) if on)
        print(f"\n{t['path']}:{t['line']} {flags}")
        print(f"  {ME}: {t['comment']['body'].strip()}{reactions_text(t['comment'])}")
        for r in t["replies"]:
            print(f"  ↳ {r['author']} ({r['at'][:16]}): {r['body'].strip()}{reactions_text(r)}")
    s = conv["summary"]
    print(f"\n{s['threads']} hilos · {s['replies']} respuestas · {s['awaiting_me']} por contestar"
          + (f" · {'se puede aprobar' if conv['can_approve'] else conv['approve_blocked']}"))


def cmd_setup(args) -> None:
    """Comprobaciones del entorno y estado del perfil; con --import-voice, destila la voz."""
    for c in run_checks():
        print(f"  {'✓' if c['ok'] else '✗'} {c['name']:<8} {c['detail']}")
    for repo in CONFIG.get("repos") or []:
        c = check_repo_access(repo)
        print(f"  {'✓' if c['ok'] else '✗'} {ORG}/{repo:<14} {c['detail']}")
    snap = setup_snapshot()
    print(f"\nperfil ({PROFILE_FILE}): {'listo' if snap['ready'] else 'incompleto, falta ' + ', '.join(snap['missing'])}")
    print(f"  usuario {ME or '-'} · nombre {CONFIG.get('name') or '-'} · repos {', '.join(CONFIG.get('repos') or []) or '-'}")
    print(f"  voz: {VOICE_FILE} ({'existe' if VOICE_FILE.exists() else 'no existe'})")
    if not args.import_voice:
        return
    if not ME:
        sys.exit("hace falta `me` en profile/config.json para importar la voz (o hazlo desde la web)")
    res = import_voice()
    print(f"\n{res['voice']}\n\n{res['comments']} comentarios · {res['cost_usd']:.2f} USD")
    if not args.yes and input(f"¿Escribir en {VOICE_FILE}? [s/N] ").strip().lower() not in ("s", "si", "sí", "y"):
        print("no se guarda")
        return
    PROFILE_DIR.mkdir(exist_ok=True)
    VOICE_FILE.write_text(res["voice"].strip() + "\n")
    print(f"guardado en {VOICE_FILE}")


def cmd_mine(args) -> None:
    """Mis PRs: las que están en borrador, con su revisión propia, y las publicadas, con lo que
    me han dicho en ellas."""
    drafts, published = my_overview()
    if not drafts and not published:
        print(f"no tienes PRs abiertas en {', '.join(CONFIG['repos'])}")
        return
    for r in drafts:
        rv = r["review"]
        st = "sin revisar" if not rv else (f"{rv['findings']} puntos" + (f" + {rv['general']} generales" if rv["general"] else "")
                                           + f" · {rv['created_at'][:16]}" + (" · COMMITS NUEVOS" if rv["stale"] else ""))
        print(f"{r['key']:<16} borrador · {st:<48} {r['title'][:50]}")
    for r in published:
        a = r["activity"]
        if not a:
            st = "sin datos de GitHub"
        else:
            verdict = ("cambios pedidos por " + ", ".join(a["changes_requested"]) if a["changes_requested"]
                       else "aprobada por " + ", ".join(a["approved"]) if a["approved"] else "sin revisar")
            st = f"{verdict} · {a['comments']} com." + (f" ({a['new']} nuevos)" if a["new"] else "")
        print(f"{r['key']:<16} publicada · {st:<47} {r['title'][:50]}")


def cmd_self_review(args) -> None:
    """Revisa una PR mía y escribe el texto para el agente (por consola o en un fichero)."""
    if args.show:
        review = load_self(args.repo, args.pr)
        if not review:
            sys.exit(f"no hay revisión propia de {args.repo}#{args.pr}: quita --show para generarla")
    else:
        pr = get_pr(args.repo, args.pr)
        if pr["author"]["login"] != ME:
            sys.exit(f"{args.repo}#{args.pr} es de {pr['author']['login']}, no tuya: para las del equipo usa `review`")
        try:
            review = self_review(pr, args.notes or "")
        except ValueError as err:
            sys.exit(f"{args.repo}#{args.pr}: {err}")
        except Skip as skip:
            sys.exit(f"{args.repo}#{args.pr}: se salta, {skip}")
    text = agent_text(review)
    if args.out:
        Path(args.out).write_text(text)
        print(f"{len(enabled_self_findings(review))} puntos · texto en {args.out}")
    else:
        print(f"\n{text}")


def cmd_status(args) -> None:
    labels = {"al-dia": "al día", "nuevos-commits": "nuevos commits", "pendiente": "pendiente"}
    for r in overview():
        st = labels[r["status"]]
        if r["last"] and r["status"] == "al-dia":
            st += f" ({r['last']['status']})"
        d = r["draft"]
        if d and d["status"] == "pending":
            st += f" · borrador {d['comments']} com." + (" OBSOLETO" if d["stale"] else "")
        extra = []
        if r["approval"]:
            extra.append("APROBADA" + ("*" if r["approval"]["sha"] != r["head"] else ""))
        c = r["conversation"]
        if c and c["replies"]:
            extra.append(f"{c['replies']} resp." + (f" ({c['new']} nuevas)" if c["new"] else ""))
        print(f"{r['key']:<16} {st:<36} {' '.join(extra):<24} {r['author']:<22} {r['title'][:50]}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("run", help="genera borradores para las PRs pendientes")
    p.add_argument("--repo", help="limita a un repo")
    p.add_argument("--max", type=int, help="tope de PRs en esta ejecución")
    p.set_defaults(fn=cmd_run)
    p = sub.add_parser("review", help="revisa una PR concreta y deja el borrador")
    p.add_argument("repo")
    p.add_argument("pr", type=int)
    p.add_argument("--full", action="store_true", help="ignora la revisión anterior y revisa toda la PR")
    p.add_argument("--publish", action="store_true", help="publica el borrador sin pasar por la web")
    p.add_argument("--notes", help="indicaciones extra para esta revisión: a qué prestar especial atención")
    p.set_defaults(fn=cmd_review)
    p = sub.add_parser("publish", help="publica un borrador existente")
    p.add_argument("repo")
    p.add_argument("pr", type=int)
    p.set_defaults(fn=cmd_publish)
    p = sub.add_parser("approve", help="aprueba una PR revisada hasta su commit actual, o con respuestas a mis comentarios")
    p.add_argument("repo")
    p.add_argument("pr", type=int)
    p.add_argument("-m", "--message", help="cuerpo opcional de la review de aprobación")
    p.add_argument("--discard-draft", action="store_true",
                   help="si hay un borrador pendiente, aprueba el commit actual sin publicar sus comentarios y lo descarta")
    p.set_defaults(fn=cmd_approve)
    p = sub.add_parser("replies", help="enseña las respuestas a mis comentarios en una PR")
    p.add_argument("repo")
    p.add_argument("pr", type=int)
    p.set_defaults(fn=cmd_replies)
    p = sub.add_parser("mine", help="mis PRs: las de borrador con su revisión propia y las publicadas con sus comentarios")
    p.set_defaults(fn=cmd_mine)
    p = sub.add_parser("self-review", help="revisa una PR mía en borrador y escribe el texto para que un agente la arregle")
    p.add_argument("repo")
    p.add_argument("pr", type=int)
    p.add_argument("--show", action="store_true", help="enseña la última revisión sin volver a revisar")
    p.add_argument("-o", "--out", help="escribe el texto en este fichero en vez de por consola")
    p.add_argument("--notes", help="indicaciones extra para esta revisión: a qué prestar especial atención")
    p.set_defaults(fn=cmd_self_review)
    p = sub.add_parser("status", help="muestra el estado de cada PR candidata (APROBADA* = commits después del approve)")
    p.set_defaults(fn=cmd_status)
    p = sub.add_parser("setup", help="comprueba el entorno y el perfil personal (profile/)")
    p.add_argument("--import-voice", action="store_true", help="destila la voz de mis comentarios en GitHub")
    p.add_argument("-y", "--yes", action="store_true", help="guarda la voz sin preguntar")
    p.set_defaults(fn=cmd_setup)
    args = ap.parse_args()
    if args.cmd != "setup" and not is_ready():
        sys.exit("UATU no está configurado: ejecuta `python3 uatu.py setup` o abre la web y completa Setup")
    args.fn(args)


if __name__ == "__main__":
    main()
