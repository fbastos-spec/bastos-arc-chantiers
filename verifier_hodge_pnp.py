"""Compile the Hodge and P vs NP chains with Lean alone (no Mathlib) and check their axioms.
Allowed: none, or propext, Quot.sound, Classical.choice; never sorryAx.
For P vs NP, Classical.choice (the axiom behind proof by contradiction) is refused too."""
import glob, re, subprocess, sys
bad = False
for d, refuse in (("hodge", {"sorryAx"}), ("pnp", {"sorryAx", "Classical.choice"}), ("le8et9", {"sorryAx"}), ("shaoyong", {"sorryAx"}), ("pgcd", {"sorryAx"}), ("langlands", {"sorryAx"})):
    for f in sorted(glob.glob(d + "/*.lean")):
        r = subprocess.run(["lean", f], capture_output=True, text=True)
        out = r.stdout + r.stderr
        used = set()
        for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", out):
            used |= {a.strip() for a in m.group(1).split(",")}
        none = out.count("does not depend on any axioms")
        stmts = out.count("axioms")
        ok = r.returncode == 0 and not (used & refuse) and "error" not in out
        print(f"{'OK  ' if ok else 'FAIL'} {f}: {stmts} statements, {none} with no axiom, others {sorted(used)}")
        if not ok:
            bad = True
            print(out)
sys.exit(1 if bad else 0)
