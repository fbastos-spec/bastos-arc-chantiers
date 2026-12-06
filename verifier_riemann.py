#!/usr/bin/env python3
"""Compile les étapes Riemann de Bastos.ARC sur le dépôt Yang-Mills épinglé (Lean 4.32.0, Mathlib 81a5d257),
rapporte toutes les erreurs d'un coup, et contrôle les axiomes."""
import graphlib, os, re, subprocess, sys, tempfile
from pathlib import Path

racine = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
def commande(*argv):
    return subprocess.check_output(argv, cwd=repo, text=True).strip()

print(commande("lake", "env", "lean", "--version"), flush=True)
sources = {f.stem: f for d in ("riemann", "figure", "birch", "navier") for f in sorted((racine / d).glob("*.lean"))}
imports = {n: re.findall(r"^import\s+([A-Za-z0-9_.]+)", f.read_text(), re.M) for n, f in sources.items()}
out = Path(tempfile.mkdtemp(prefix="arc-riemann-"))
env = os.environ.copy()
env["LEAN_PATH"] = str(out) + os.pathsep + commande("lake", "env", "printenv", "LEAN_PATH")
lean = commande("lake", "env", "which", "lean")

graph = graphlib.TopologicalSorter({n: [d for d in imports[n] if d in sources] for n in sources})
ordre = list(graph.static_order())
echecs, sautes, ok = {}, [], []
autorises = {"propext", "Classical.choice", "Quot.sound"}
mauvais_axiomes = {}
for n in ordre:
    if any(d in echecs or d in sautes for d in imports[n] if d in sources):
        sautes.append(n); continue
    f = sources[n]
    print("==", n, flush=True)
    p = subprocess.run([lean, "--root=" + str(f.parent), "-o", str(out / (n + ".olean")), str(f)],
                       cwd=repo, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    texte = " ".join(p.stdout.split())
    if p.returncode or "declaration uses 'sorry'" in p.stdout:
        echecs[n] = p.stdout
        print(p.stdout, flush=True)
        continue
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", texte):
        ax = {a.strip() for a in m[2].split(",") if a.strip()} - autorises
        if ax:
            mauvais_axiomes[m[1]] = ax
    ok.append(n)

print(f"\n{len(ok)} modules compilés sur {len(sources)}.")
if echecs: print("En erreur :", ", ".join(echecs))
if sautes: print("Non tentés (dépendent d'un module en erreur) :", ", ".join(sautes))
if mauvais_axiomes: print("Axiomes non standard :", mauvais_axiomes)
if echecs or sautes or mauvais_axiomes:
    sys.exit(1)
print("Tout compile ; seuls propext, Classical.choice et Quot.sound sont utilisés.")
