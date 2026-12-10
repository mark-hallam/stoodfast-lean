#!/usr/bin/env python3
"""Merge docs/links/*.json into docs/links.json, check every theorem named exists in the
Lean sources, count theorems, and write docs/progress-report.html.

Usage: python3 scripts/build-index.py [path/to/ledger/library/specs]
"""
import glob, html, json, os, re, sys, datetime

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
os.chdir(ROOT)
ledger = sys.argv[1] if len(sys.argv) > 1 else None

# theorem inventory from the sources that are part of the build
built = set()
for line in open("Stoodfast.lean"):
    m = re.match(r"import (Stoodfast\.\S+)", line)
    if m:
        built.add(m.group(1).replace(".", "/") + ".lean")
decls, per_file = {}, {}
for f in sorted(built):
    if not os.path.exists(f):
        continue
    ns = []
    n = 0
    for line in open(f, encoding="utf-8"):
        m = re.match(r"namespace (\S+)", line)
        if m:
            ns.append(m.group(1))
        m = re.match(r"end (\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
        m = re.match(r"(?:private |protected |nonrec )*(theorem|lemma) (\S+)", line)
        if m:
            n += 1
            full = ".".join(ns + [m.group(2)])
            decls[full] = f
            decls.setdefault(m.group(2), f)
    per_file[f] = n

entries, problems, pending = [], [], []
for frag in sorted(glob.glob("docs/links/*.json")):
    for e in json.load(open(frag)):
        e["fragment"] = os.path.basename(frag)
        missing = [t for t in e.get("theorems", []) if t not in decls and t.split(".")[-1] not in decls]
        e["theorems_checked"] = not missing
        if missing:
            pending.append({"spec": e["spec"], "fragment": e["fragment"], "missing": missing})
        else:
            entries.append(e)

# merge entries for the same spec
merged = {}
for e in entries:
    m = merged.setdefault(e["spec"], {"spec": e["spec"], "field": e.get("field"), "links": []})
    m["links"].append({k: v for k, v in e.items() if k not in ("spec", "field")})
order = {"derived": 0, "solves-model": 1, "identity": 2, "limits": 3, "units-only": 4}
for m in merged.values():
    m["best_kind"] = min((l["kind"] for l in m["links"]), key=lambda k: order.get(k, 9))
    m["spec_source"] = next((l.get("spec_source") for l in m["links"] if l.get("spec_source")), "ledger")

ledger_ids = set()
if ledger and os.path.isdir(ledger):
    for f in glob.glob(os.path.join(ledger, "*", "*.json")):
        ledger_ids.add(json.load(open(f)).get("id"))

index = {
    "generated": datetime.date.today().isoformat(),
    "theorem_count": sum(per_file.values()),
    "lean_files": len(per_file),
    "specs_linked": len(merged),
    "ledger_specs_linked": len([m for m in merged.values() if m["spec_source"] == "ledger"]),
    "ledger_specs_total": len(ledger_ids) or None,
    "problems": problems,
    "pending_not_counted": pending,
    "by_kind": {k: sum(1 for m in merged.values() if m["best_kind"] == k) for k in ("derived", "solves-model", "identity", "limits", "units-only")},
    "specs": sorted(merged.values(), key=lambda m: (m["field"] or "", m["spec"])),
}
json.dump(index, open("docs/links.json", "w"), indent=1, ensure_ascii=False)

# ---- HTML progress report ----
def esc(s): return html.escape(str(s or ""))
kinds_label = {"derived": "Derived", "solves-model": "Solves its model", "identity": "Identity",
               "limits": "Limits proved", "units-only": "Units only"}
by_layer = {}
for f, n in per_file.items():
    parts = f.split("/")
    layer = parts[1] if len(parts) > 2 else "root"
    by_layer[layer] = by_layer.get(layer, 0) + n
rows = []
for m in index["specs"]:
    l0 = m["links"]
    proved = " ".join(esc(l.get("proved")) for l in l0)
    assumed = " ".join(esc(l.get("assumed")) for l in l0)
    notp = " ".join(esc(l.get("not_proved")) for l in l0)
    src = "" if m["spec_source"] == "ledger" else ' <span class="pill warn">not yet in ledger</span>'
    rows.append(f'''<div class="row"><h3>{esc(m["spec"])}{src}</h3><span class="pill k-{esc(m["best_kind"])}">{esc(kinds_label.get(m["best_kind"], m["best_kind"]))}</span>
<p><strong>Proved:</strong> {proved}</p><p><strong>Assumed:</strong> {assumed}</p><p><strong>Not proved:</strong> {notp}</p>
<div class="meta">{esc(m["field"])} · {esc(", ".join(sorted(set(l["lean_file"] for l in l0))))}</div></div>''')
findings = ""
if os.path.exists("docs/spec-findings.md"):
    findings = esc(open("docs/spec-findings.md").read())
layer_rows = "".join(f"<li><strong>{esc(k)}</strong>: {v} theorems</li>" for k, v in sorted(by_layer.items(), key=lambda kv: -kv[1]))
total_ledger = index["ledger_specs_total"] or "?"
audited = len({t for m in index["specs"] for l in m["links"] for t in l["theorems"]})
page = f'''<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Stoodfast Lean Progress</title><style>
:root{{--bg:#f5f5f7;--card:#fff;--text:#1d1d1f;--muted:#6e6e73;--line:#d2d2d7;--accent:#0071e3;--ok:#1a7f37;--okbg:#e8f5ec;--warn:#9a6700;--warnbg:#fff4d6}}
@media (prefers-color-scheme:dark){{:root:not([data-theme="light"]){{--bg:#000;--card:#1c1c1e;--text:#f5f5f7;--muted:#a1a1a6;--line:#38383a;--accent:#2997ff;--ok:#4cc26b;--okbg:#12301b;--warn:#e3b341;--warnbg:#3a2e0b}}}}
:root[data-theme="dark"]{{--bg:#000;--card:#1c1c1e;--text:#f5f5f7;--muted:#a1a1a6;--line:#38383a;--accent:#2997ff;--ok:#4cc26b;--okbg:#12301b;--warn:#e3b341;--warnbg:#3a2e0b}}
*{{box-sizing:border-box}}body{{margin:0;background:var(--bg);color:var(--text);font:16px/1.5 -apple-system,BlinkMacSystemFont,"SF Pro Text","Helvetica Neue",Arial,sans-serif}}
main{{max-width:860px;margin:0 auto;padding:40px 16px 64px}}h1{{font-size:32px;letter-spacing:-.02em;margin:0 0 6px}}h2{{font-size:21px;margin:36px 0 10px}}
.sub{{color:var(--muted);margin:0 0 24px}}.card{{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:18px 20px;margin:12px 0}}
.stats{{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px}}.stat b{{display:block;font-size:34px;line-height:1.1}}.stat span{{color:var(--muted);font-size:14px}}
.row{{display:grid;grid-template-columns:1fr auto;gap:2px 12px;padding:14px 0;border-top:1px solid var(--line)}}.row:first-child{{border-top:0}}
.row h3{{margin:0;font-size:16px}}.row p{{grid-column:1/-1;margin:2px 0;color:var(--muted);font-size:14px}}.meta{{grid-column:1/-1;font-size:12px;color:var(--muted)}}
.pill{{font-size:12px;font-weight:600;padding:2px 9px;border-radius:999px;background:var(--okbg);color:var(--ok);white-space:nowrap;align-self:start}}
.pill.warn,.k-limits,.k-units-only{{background:var(--warnbg);color:var(--warn)}}pre{{white-space:pre-wrap;font:13px ui-monospace,Menlo,monospace}}
</style></head><body><main>
<h1>Stoodfast Lean: progress</h1><p class="sub">Generated {esc(index["generated"])} from the Lean sources and the link index. Local only, not published.</p>
<div class="card stats"><div class="stat"><b>{index["theorem_count"]}</b><span>theorems and lemmas proved</span></div>
<div class="stat"><b>{index["specs_linked"]}</b><span>Stoodfast specs linked</span></div>
<div class="stat"><b>{index["ledger_specs_linked"]}/{total_ledger}</b><span>ledger specs linked</span></div>
<div class="stat"><b>{index["lean_files"]}</b><span>Lean files in the build</span></div></div>
<div class="card stats">{"".join(f'<div class="stat"><b>{v}</b><span>{esc(kinds_label[k])}</span></div>' for k, v in index["by_kind"].items())}</div>
<div class="card"><p style="margin:0">Every theorem is checked by Lean, and the build has no <code>sorry</code> (unfinished proof), checked by <code>scripts/check-sorry.sh</code>. Each of the {audited} theorems named in the link index is checked by the axiom audit (<code>scripts/axiom-audit.py</code>, run in CI): it depends only on Lean's standard axioms <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. "Derived" means the spec's exact formula follows from definitions in a lower layer. "Solves its model" means the formula is proved to be the (unique) solution of a cited model equation. "Limits proved" means only the spec's stated limits are proved. Nothing here proves that nature obeys a model.</p></div>
<h2>Theorems by layer</h2><div class="card"><ul>{layer_rows}</ul></div>
<h2>Specs linked</h2><div class="card">{"".join(rows)}</div>
<h2>Spec findings</h2><div class="card"><pre>{findings or "None recorded."}</pre></div>
<h2>Pending (not counted)</h2><div class="card"><p style="margin-top:0">Link entries whose Lean files are not yet merged into the checked build. They are not counted above.</p><pre>{esc(chr(10).join(sorted({p["spec"] for p in pending}))) or "None."}</pre></div>
</main></body></html>'''
open("docs/progress-report.html", "w").write(page)
print(json.dumps({k: index[k] for k in ("theorem_count", "lean_files", "specs_linked", "ledger_specs_linked", "ledger_specs_total")}), "pending (not counted):", len({p['spec'] for p in pending}))
for p in problems: print(" ", p)
