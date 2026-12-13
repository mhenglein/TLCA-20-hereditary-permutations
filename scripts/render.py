#!/usr/bin/env python3
"""Create the offline reading copy with Pandoc 3.11 and native MathML."""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PARTS = [
    ("overview", "Results", "README.md"),
    ("proof", "Typing proof", "proof.md"),
    ("meta", "Reduction and expansion", "metatheory.md"),
    ("negative", "Non-enumerability", "negative.md"),
    ("families", "Arbitrary type families", "families.md"),
    ("coverage", "Finite approximation", "coverage.md"),
    ("checks", "Reproduction", "README.md"),
    ("reviews", "Review record", "reviews/README.md"),
    ("sources", "Sources and scope", "sources.md"),
]
LINKS = {source: slug for slug, _, source in reversed(PARTS)}
TITLE = "Type characterization of hereditary permutations"
STYLE = """
:root{--ink:#202b33;--teal:#046257;--tan:#935123;--line:#ccd7d3;
      --sans:system-ui,-apple-system,sans-serif}
*{box-sizing:border-box}
html{scroll-padding-top:1.4rem;background:#fffeFA;color:var(--ink)}
body{margin:0 auto;padding:0 32px 8em;max-width:1130px;
     display:grid;grid-template-columns:218px minmax(0,750px);gap:6%;
     font:19px/1.65 Georgia,"Times New Roman",serif;overflow-wrap:anywhere}
nav{align-self:start;position:sticky;top:2.8rem;padding-top:4px;
    font:500 14px/1.45 var(--sans);max-height:calc(100vh - 4em);overflow:auto}
nav a{display:block;padding:8px 0;text-decoration:none;color:#334b56}
nav span,.chapter,.series{color:var(--tan);font:600 12px/1.45 var(--sans);letter-spacing:.09em}
nav span{margin-right:10px}
.series{text-transform:uppercase;padding-bottom:16px;border-bottom:1px solid var(--line);margin-bottom:10px}
main{min-width:0}
section{padding-top:2.8rem;margin-top:3rem;border-top:1px solid var(--line)}
section:first-child{margin:0;border:0}
.chapter{color:var(--teal);text-transform:uppercase;margin:0 0 14px}
h1,h2,h3{line-height:1.18;color:#152e38;letter-spacing:-.018em;text-wrap:balance;break-after:avoid}
h1{font-size:2.1em;font-weight:500;margin:0 0 .84em}
#overview h1{font-size:clamp(2.15em,4.4vw,2.95em);letter-spacing:-.03em}
h2{font-size:1.54em;font-weight:500;margin:1.7em 0 .6em}
h3{font:650 1.02em/1.35 var(--sans);margin:1.6em 0 .6em;letter-spacing:0}
#overview h1+p{font-size:1.15em;line-height:1.5}
p{margin:.84em 0;orphans:3;widows:3}
a{color:var(--teal);text-decoration-thickness:1px;text-underline-offset:3px}
a:hover,a:focus{color:var(--tan);text-decoration:underline}
a:focus-visible{outline:2px solid currentColor;outline-offset:3px}
ul,ol{padding-left:1.5em}li{margin-bottom:.6em}li::marker{color:var(--teal)}
code{font: .86em/1.5 ui-monospace,Menlo,monospace;color:#603e28}
pre{padding:.7em 1em;background:#f0f4f1;border-left:3px solid var(--teal);white-space:pre-wrap}
.wide,.formula{max-width:100%;overflow-x:auto;margin:1.4em 0;break-inside:avoid}
.formula{color:#102f3e;padding:6px 0}
math{font-family:"STIX Two Math","Cambria Math","Latin Modern Math",math}
math[display=block]{display:block math;width:max-content;max-width:none;margin:0 auto;font-size:1.1em}
table{width:100%;border-spacing:0;border-collapse:collapse;
    font:15px/1.48 var(--sans);text-align:left}
td,th{padding:11px 12px;border-bottom:1px solid var(--line);vertical-align:top}
th{background:#eff4f1;color:#234849}
td:first-child,th:first-child{width:53%}
#proof td:not(:first-child),#proof th:not(:first-child){text-align:center;white-space:nowrap}
#proof table{min-width:525px}
.back{display:inline-block;text-decoration:none;font:500 13px/1.5 var(--sans);margin-top:1.3em}
@media(max-width:940px){
 body{display:block;max-width:795px;padding:0 23px 5rem;font-size:18px}
 nav{display:flex;flex-wrap:wrap;gap:2px 17px;position:static;padding:22px 0 18px;
     max-height:none;border-bottom:1px solid var(--line)}
 nav a{padding:4px 0;font-size:13px}nav span{display:none}
 .series{width:100%;padding-bottom:0;border:0;margin:0 0 8px}
 section{padding-top:1.7rem}
}
@media(max-width:540px){
 body{font-size:17px;padding:0 17px 4rem;line-height:1.58}
 h1{font-size:1.9em}h2{font-size:1.4em}
 nav{gap:0 13px}.chapter{font-size:11px}
 #overview h1+p{font-size:1.07em}
 td,th{font-size:13px;padding:8px}
 #proof table{min-width:0}
 #proof td,#proof th{padding:8px 5px}
 .formula math{font-size:.9em}
}
@media print{
 @page{margin:19mm}
 body{display:block;padding:0;font-size:11pt;max-width:none}
 nav,.back{display:none}
 html{background:white}a{color:inherit;text-decoration:none}
 section{break-before:page;margin:0;border:0;padding:0}
 section:first-child{break-before:auto}
 .wide,.formula{overflow:visible}
 table,td,th{font-size:9pt}
 tr,pre{break-inside:avoid}
}
"""


def render(slug, label, source, number):
    raw = (ROOT / source).read_text()
    if slug == "overview":
        raw = raw.split("## Read the argument")[0]
        raw = raw.replace(" · [Offline HTML](paper.html)", "")
        raw = raw.replace("# TLCA 20 · ", "# ")
    if slug == "checks":
        raw = "# Reproduce the checks\n" + raw.split("## Reproduce\n")[1]
    if slug == "reviews":
        raw = raw.replace("](../", "](")
    out = subprocess.run(["pandoc", "-f", "markdown+tex_math_dollars", "-t", "html5",
                          "--math-method=mathml", "--wrap=none", "--fail-if-warnings",
                          "--syntax-highlighting=none"], input=raw, capture_output=True, text=True)
    if out.returncode or out.stderr:
        raise SystemExit(out.stderr)
    body = re.sub(r'<colgroup>.*?</colgroup>\n', '', out.stdout, flags=re.S)
    body = body.replace('<table>', '<div class="wide"><table>').replace('</table>', '</table></div>')
    body = body.replace('<p><math display="block"', '<p class="formula"><math display="block"')
    for filename, target in LINKS.items():
        body = body.replace(f'href="{filename}#', 'href="#')
        body = body.replace(f'href="{filename}"', f'href="#{target}"')
    name = "TLCA 20 &nbsp; / &nbsp; Lean 4 verification" if number == 1 else f"{number:02d} &nbsp; / &nbsp; {label}"
    return (f'<section id="{slug}"><div class="chapter">{name}</div>\n{body}'
            '<a class="back" href="#contents">↑ Contents</a></section>')


nav = '\n'.join(f'<a href="#{s}"><span>{n:02d}</span>{label}</a>'
                for n, (s, label, _) in enumerate(PARTS, 1))
main = '\n'.join(render(*part, n) for n, part in enumerate(PARTS, 1))
page = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{TITLE} · TLCA 20</title>
<link rel="icon" href="data:,">
<style>{STYLE}</style>
</head>
<body>
<nav aria-label="Contents" id="contents">
<div class="series">TLCA 20 &nbsp; / &nbsp; Contents</div>
{nav}
</nav>
<main>
{main}
</main>
</body>
</html>
"""
ids = re.findall(r' id="([^"]+)"', page)
if len(ids) != len(set(ids)):
    raise SystemExit("Duplicate anchor")
for link in re.findall(r'href="([^"]+)"', page):
    if link.startswith(("https://", "data:")):
        continue
    if not (link[1:] in ids if link.startswith("#") else (ROOT / link).is_file()):
        raise SystemExit(f"Unresolved link {link}")
(ROOT / "paper.html").write_text(page)
print("Saved paper.html with", len(ids), "anchors and", page.count("<math "), "formulas.")
