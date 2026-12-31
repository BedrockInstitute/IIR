#!/usr/bin/env python3
"""Check the paired papers, link to Lean declarations and build a local index.

The only dynamic input to the links is the environment exported by
tools/Declarations.lean after a successful Lake build. No network access.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import html
import os
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER, SITE, TOOLS = [ROOT / d for d in ("paper", "online", "tools")]
TITLES = {"en": "The Proof-Theoretic Strength of General Indexed Induction–Recursion: An Exact Classification by Universe Levels",
          "zh": "一般索引归纳递归的证明论强度：按宇宙层级的精确分类"}
LANGS = list(TITLES)
ESC = html.escape

def require(test, message):
    if not test:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8")


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def compare(path, text, update):
    if update:
        write(path, text)
    require(path.is_file() and read(path) == text,
            f"{path.name} is stale. Inspect changes before updating the reference files.")


def parse_table(path):
    table = {}
    for line in read(path).splitlines():
        key, value = line.split("\t")
        require(key and key not in table, f"missing or duplicate entry {key}")
        table[key] = value
    return table


def check_dependencies(update):
    roots = read(TOOLS / "roots.txt").splitlines()
    require(roots and roots == sorted(set(roots)), "check tools/roots.txt")
    used = parse_table(SITE / "axioms.tsv")
    require(set(used) == set(roots), "the audit and the root list disagree")
    normalize = lambda names: " ".join(sorted(names.split()))
    counts = collections.Counter(normalize(used[n]) for n in roots)
    rules = {"propext", "Classical.choice", "Quot.sound"}
    require(all(set(names.split()) <= rules for names in counts), "unexpected axiom")
    report = "".join(f"{n}\t{normalize(used[n])}\n" for n in roots)
    compare(TOOLS / "expected.tsv", report, update)
    print(f"Transitive axioms for {len(roots)} roots")
    for group, count in sorted(counts.items()):
        print(f"  {count:4}  {group or '(none)'}")
    return used


def inspect_sources():
    sources = {}
    for path in sorted([ROOT / "IIR.lean", *(ROOT / "IIR").rglob("*.lean")]):
        require(path.is_file() and not path.is_symlink(), f"bad source path {path}")
        relative = path.relative_to(ROOT)
        mod = ".".join(relative.with_suffix("").parts)
        require(re.fullmatch(r"IIR(?:\.[a-zA-Z_0-9]+)*", mod), f"bad module name {mod}")
        source = read(path)
        # This supplemental lint is deliberately distinct from the kernel audit.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
        found = re.search(r"\b(?:sorry|sorryAx|admit|unsafe|partial|axiom|native_decide|"
                          r"implemented_by|extern|run_cmd|run_tac)\b", code)
        require(found is None, f"inspect {relative}, {found}")
        sources[mod] = (relative.as_posix(), source)
    require(sources, "no sources found")
    unseen = set(sources)
    todo = ["IIR"]
    while todo:
        module = todo.pop()
        require(module in sources, f"missing module {module}")
        if module in unseen:
            unseen.remove(module)
            src = sources[module][1]
            todo.extend(re.findall(r"^(?:(?:public|private)\s+)?import (?:all\s+)?(IIR[.\w]+)\b", src, re.M))
    require(not unseen, f"unreachable Lean sources: {sorted(unseen)}")
    return sources


def get_positions(sources):
    data = read(SITE / "declarations.tsv").splitlines()
    require(data and data[-1] == "COMPLETE", "incomplete Lean index")
    sizes = {m: len(source.splitlines()) for m, (_, source) in sources.items()}
    positions = {}
    for row in data[:-1]:
        m, n, hit, start, col, end, stop = row.split("\t")
        require(m in sources and n not in positions, f"bad declaration {n}")
        if start != "-":
            require(1 <= int(start) <= int(end) <= sizes[m] + 1, f"invalid span for {n}")
            require(int(col) >= 0 and int(stop) >= 0, f"invalid column for {n}")
        positions[n] = (m, start, end, hit)
    return positions


def check_links(positions, sources, used, update):
    links = parse_table(TOOLS / "links.tsv")
    calls, spans = [], []
    for key, name in sorted(links.items()):
        require(re.fullmatch("[a-zA-Z0-9-]+", key), f"bad proof key {key}")
        require(name in positions and name in used, f"unaudited target {name}")
        mod, start, end, hit = positions[name]
        require(start != "-" and hit == "Y", f"missing source range for {name}")
        path, contents = sources[mod]
        line = contents.splitlines()[int(start)-1]
        require(line.strip(), f"empty line at {path}:{start}")
        calls.append(f"\\proofsource{{{key}}}{{{path}}}{{{start}}}\n")
        digest = hashlib.sha256(contents.encode()).hexdigest()
        spans.append(f"{key}\t{name}\t{path}\t{start}\t{end}\t{digest}\n")
    compare(PAPER / "codelinks.tex", "".join(calls), update)
    compare(TOOLS / "locations.tsv", "".join(spans), update)
    print(f"Verified {len(links)} paper keys for {len(set(links.values()))} declarations.")
    return links


def contents(book, lang):
    # One level of inputs. The preamble contains the only generated input.
    body = read(PAPER / f"{book}.{lang}.tex")
    files = re.findall(r"\\input\{([-\w.]+\.tex)\}", body)
    require(files and files[0] == f"header.{lang}.tex", "unexpected preamble")
    text = "".join(read(PAPER / path) for path in files) + "\\end{document}\n"
    title = TITLES[lang]
    printed = title if lang == "en" else title.replace("：", "：" + r"\\")
    require(r"\title{" + printed in text and "pdftitle={" + title in text,
            f"check title or PDF metadata in {book}.{lang}")
    return text.split(r"\begin{document}", 1)[1]



def notation(text, where):
    # Compare mathematical notation in displayed formulas, allowing translated
    # \text and different sentence-final punctuation. This is a consistency
    # check only. The surrounding assertions need independent review.
    pattern = (r"(?<!\\)\\\[[\s\S]*?(?<!\\)\\\]|"
               r"\\begin\{(align\*?|equation\*?|gather\*?)\}[\s\S]*?\\end\{\1\}")
    result = []
    for m in re.finditer(pattern, text):
        expr = re.sub(r"\\(?:text|mbox)(?:rm|up|it|sc|bf|sl|sf)?\{[^{}]*\}", "TEXT", m[0])
        expr = re.sub(r"\s+", "", expr)
        result.append(expr.replace(r".\]", r"\]"))
    inline = re.findall(r"(?<!\\)\$([^$]+)(?<!\\)\$", text)
    for formula in result + inline:
        math = re.sub(r"\\(?:text|mbox)(?:rm|up|it|sc|bf|sl|sf)?\{[^{}]*\}", "", formula)
        require(math.isascii(), f"inspect raw glyphs in math ({where}): {formula[:140]}")
    return result

def check_tex(book, lang):
    text = contents(book, lang)
    text = re.sub(r"(?<!\\)%[^\n]*", "", text)
    where = book + "." + lang
    stack = ["document"]
    for match in re.finditer(r"\\(begin|end)\{([^{}]+)\}", text):
        what, env = match.groups()
        if what == "begin":
            stack.append(env)
        else:
            require(stack and stack.pop() == env, f"unmatched {env} in {where}")
    require(not stack, f"unclosed {stack} in {where}")
    depth = 0
    for mark in re.findall(r"(?<!\\)[{}]", text.replace("\\\\", " ")):
        depth += 1 if mark == "{" else -1
        require(depth >= 0, f"misplaced closing brace in {where}")
    require(not depth, f"unclosed brace in {where}")
    math = re.findall(r"(?<!\\)\\\[([\s\S]*?)(?<!\\)\\\]", text)
    require(len(math) == len(re.findall(r"(?<!\\)\\\[", text))
            == len(re.findall(r"(?<!\\)\\\]", text)), f"unclosed display in {where}")
    require(len(re.findall(r"(?<!\\)\$", text)) % 2 == 0, f"inline math in {where}")
    labels = re.findall(r"\\label\{([^{}]+)\}", text)
    refs = set(re.findall(r"\\(?:eqref|ref|pageref)\{([^{}]+)\}", text))
    require(len(labels) == len(set(labels)), f"duplicate label in {where}")
    require(refs <= set(labels), f"unresolved labels in {where}: {refs-set(labels)}")
    citations = {v.strip() for line in re.findall(r"\\cite(?:\[[^]]*\])?\{([^{}]+)\}", text)
                 for v in line.split(",")}
    bibliography = set(re.findall(r"\\bibitem\{([^{}]+)\}", text))
    require(citations == bibliography, f"bibliography in {where}: {citations ^ bibliography}")
    structure = re.findall(r"\\((?:sub)*section)\b", text)
    proofs = re.findall(r"\\code\{([^{}]+)\}", text)
    print(f"{where}: {len(labels)} labels, {len(math)} bracketed displays, {len(proofs)} proof links")
    return labels, citations, structure, notation(text, where), proofs


def check_articles(links):
    seen = set()
    for book in ("iir", "supplement"):
        left, right = (check_tex(book, lang) for lang in LANGS)
        require(left == right, f"section, reference, display or proof-link mismatch in {book}")
        seen.update(left[-1])
    require(seen == links.keys(), f"proof keys differ: {seen ^ links.keys()}")


STYLE = """
:root{color-scheme:light dark;--ink:#17263c;--paper:#fffefa;--hint:#526173;
--stroke:#c9d0d1;--link:#005f63;--focus:#ffedbf;--tint:#eef5f1}
@media(prefers-color-scheme:dark){
:root{--ink:#edefed;--paper:#16212b;--hint:#c2caca;--stroke:#44535d;
--link:#8ad7d7;--focus:#5b4525;--tint:#1c303b}}
body{margin:0 auto;color:var(--ink);background:var(--paper);
font:17px/1.6 system-ui,sans-serif;max-width:68rem;padding:2rem 5% 6rem}
h1,h2{font:600 clamp(1.6rem,4vw,2.5rem)/1.22 Georgia,serif;overflow-wrap:anywhere}
h2{font-size:1.5rem;margin:2.5rem 0 .7rem}
a{color:var(--link);text-decoration-thickness:.06em;text-underline-offset:.14em}
a:hover{text-decoration-thickness:.13em}
p{max-width:78ch}nav{display:flex;gap:.8rem 1.5rem;flex-wrap:wrap}
nav,summary{font-weight:600}
small,.muted{color:var(--hint)}
table{border-collapse:collapse;width:100%;text-align:left}
th,td{vertical-align:top;border-bottom:1px solid var(--stroke);
padding:.5rem .7rem;overflow-wrap:anywhere}
code,pre{font:15px/1.55 ui-monospace,Menlo,Consolas,monospace}
code{overflow-wrap:anywhere}
summary{cursor:pointer;background:var(--tint);padding:.4rem .7rem;margin:.5rem 0}
ul{list-style:none;padding-left:1.3rem}
li{margin-bottom:.2rem}
@media(min-width:50rem){.modules{columns:2;column-gap:2rem}.modules li{break-inside:avoid}}
pre{tab-size:2;white-space:pre-wrap;overflow-wrap:anywhere}
.line{display:block;min-height:1.55em;padding-left:5rem;text-indent:-5rem;scroll-margin-top:25vh}
.num{user-select:none;display:inline-block;text-align:right;width:3.9rem;
padding-right:1.1rem;text-indent:0;text-decoration:none;color:var(--hint)}
.line:target{background:var(--focus)}
"""


def page(file, title, body):
    css = Path(os.path.relpath(SITE / "style.css", file.parent)).as_posix()
    write(file, '<!doctype html>\n<html lang="en"><meta charset="utf-8">'
          '<meta name="viewport" content="width=device-width, initial-scale=1">'
          f'<title>{ESC(title)}</title><link rel="stylesheet" href="{css}">'
          f'<body><main>{body}</main></body></html>\n')


def declaration_index(sources, positions, links, used):
    write(SITE / "style.css", STYLE)
    buckets = collections.defaultdict(list)
    for name, (mod, line, end, _) in sorted(positions.items()):
        buckets[mod].append((name, line, end))
    modules = []
    for mod, (path, source) in sources.items():
        url = f"source/{path}.html"
        file = SITE / url
        index = Path(os.path.relpath(SITE / "index.html", file.parent)).as_posix()
        header = (f'<nav><a href="{index}">Paper and proofs</a>'
                  f'<a href="{index}#modules">Modules</a></nav>'
                  f'<h1>{ESC(mod)}</h1>')
        names, generated = [], []
        for n, line, end in buckets[mod]:
            label = f"<code>{ESC(n)}</code>"
            if line == "-":
                generated.append(f"<li>{label}</li>")
            else:
                names.append(f'<li><a href="#L{line}">{label}</a>'
                             f' <small>{line}–{end}</small></li>')
        modules.append(f'<li><a href="{url}"><code>{ESC(mod)}</code></a>'
                       f' <small>{len(names)}</small></li>')
        groups = [(names, "Declarations with source ranges"),
                  (generated, "Additional constants without source ranges")]
        for rows, caption in groups:
            if rows:
                header += (f'<details><summary>{caption} ({len(rows)})</summary>'
                           f'<ul>{"".join(rows)}</ul></details>')
        lines = []
        for n, line in enumerate(source.splitlines(), 1):
            lines.append(f'<span class="line" id="L{n}"><a class="num" href="#L{n}">'
                         f'{n}</a>{ESC(line)}</span>')
        page(file, mod, header + f'<pre>{"".join(lines)}</pre>')

    by_name = collections.defaultdict(list)
    for key, n in links.items():
        by_name[n].append(key)
    citations = []
    for n, keys in sorted(by_name.items()):
        m, line, end, _ = positions[n]
        path = sources[m][0]
        href = f"source/{path}.html#L{line}"
        ax = ESC(used[n]) or "none"
        citations.append(f'<tr><td><a href="{href}"><code>{ESC(n)}</code></a>'
                         f'<br><small>{ESC(m)} · {line}–{end}</small></td>'
                         f'<td>{ESC(", ".join(keys))}</td><td><code>{ax}</code></td></tr>')
    with_range = sum(line != "-" for _, line, _, _ in positions.values())
    title = TITLES["en"]
    page(SITE / "index.html", title, f"""
    <nav><a href="#paper">Proof references</a><a href="#modules">Modules</a>
    <a href="declarations.tsv">Full index (TSV)</a><a href="axioms.tsv">Axioms (TSV)</a></nav>
    <h1>{ESC(title)}</h1><p lang="zh">{ESC(TITLES['zh'])}</p>
    <p>The links below locate the declarations cited in the main paper and the
    technical supplement. The last column reports the transitive axioms of
    each declaration in the Lean metatheory.</p>
    <p>There are {len(sources):,} source files and {len(positions):,} project constants.
    Lean supplies source ranges for {with_range:,} of them.
    Each source page also lists constants for which Lean supplies only a module.</p>
    <h2 id="paper">Proof references</h2>
    <table><thead><tr><th>Declaration and source</th><th>Paper keys</th>
    <th>Lean axioms</th></tr></thead><tbody>{''.join(citations)}</tbody></table>
    <h2 id="modules">Modules</h2>
    <p>The number beside each module counts entries with source ranges.
    Source line numbers are permanent links within this edition.</p>
    <ul class="modules">{''.join(sorted(modules))}</ul>""")
    print(f"Indexed {len(positions)} project constants, {with_range} with ranges, in {len(sources)} files.")


def typeset(engine, selected):
    binary = shutil.which(engine)
    require(binary, f"{engine} is not on PATH")
    for book in ("iir", "supplement"):
        for lang in selected:
            name = f"{book}.{lang}"
            tex = name + ".tex"
            if engine == "xelatex":
                command = [binary, "-no-shell-escape", "-halt-on-error",
                           "-interaction=nonstopmode", "-file-line-error", tex]
                for _ in range(3):
                    subprocess.run(command, check=True, cwd=PAPER)
            else:
                subprocess.run([binary, "--only-cached", "--keep-logs", tex],
                               check=True, cwd=PAPER)
            pdf = PAPER / (name + ".pdf")
            require(pdf.is_file() and pdf.stat().st_size, f"{pdf.name} was not produced")
            log = (PAPER / (name + ".log")).read_text(encoding="utf-8", errors="replace")
            problems = re.findall(
                r"^.*(?:Missing character|undefined references|multiply defined|"
                r"Reference .+ undefined|Citation .+ undefined|Overfull \\[hv]box|"
                r"Rerun to get|Token not allowed in a PDF string).*$", log, re.M)
            require(not problems, f"{name}\n" + "\n".join(problems))
            pages = re.search(r"\((\d+) pages?[,)]", log)
            print(name, (pages[1] + " pages") if pages else "check page count in PDF")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true",
                        help="replace reviewed axiom, locator and TeX tables after inspection")
    parser.add_argument("--pdf", choices=["xelatex", "tectonic"])
    parser.add_argument("--language", choices=LANGS, help="limit typesetting to one language")
    parser.add_argument("--check-only", action="store_true", help="skip HTML generation")
    args = parser.parse_args()
    used = check_dependencies(args.refresh)
    sources = inspect_sources()
    pos = get_positions(sources)
    links = check_links(pos, sources, used, args.refresh)
    check_articles(links)
    if not args.check_only:
        declaration_index(sources, pos, links, used)
    if args.pdf:
        typeset(args.pdf, [args.language] if args.language else LANGS)


if __name__ == "__main__":
    main()
