# Bastos.ARC · Lean

**Filipe Bastos** · ARC, Architecture of Relational Coherence · **[bastosfilipe.com](https://bastosfilipe.com)** · ORCID [0009-0003-6671-1323](https://orcid.org/0009-0003-6671-1323) · CC BY 4.0

Lean 4 chantiers of the ARC corpus. Every number is read as n = 9 × turns + address, the 9 kept as closure, never written 0. Every push is checked; no `sorry`; only `propext`, `Classical.choice` and `Quot.sound`.

| Folder | Subject | Lean |
|:--|:--|:--|
| `langlands/` | Langlands reciprocity, lower floors, without modulo, curves or continuation | Lean alone |
| `riemann/` | Riemann: the continuation is the gap | Mathlib (and Lean alone for step 52) |
| `hodge/`, `pnp/` | Hodge, P vs NP | Lean alone |
| `navier/`, `le8et9/`, `shaoyong/`, `pgcd/` | Navier-Stokes, the 8 and the 9, Shao Yong, the greatest common measure | Lean alone |
| `birch/`, `figure/` | Birch and Swinnerton-Dyer, the fundamental figure | Mathlib |

## Langlands (`langlands/`)

Three files in Lean alone, no Mathlib, compiled on 1 January 2027. They read the lower floors of the reciprocity claimed by the anonymous repository `constantterm/gln` (29 December 2026) through the pairs of inversion (1, 8), (2, 7), (3, 6), (4, 5) around the empty centre 4.5.

- **`LaCascadeDeuxCarres.lean`** · Every number is the sum of its 1–9 cascade plus a packet of eights, so the cascade decides the two squares. Pascal's row 1 2 1 turns the prime 4² + 11² = 137 into the point count 4² + 12² = 160 of their curve y² = x³ − x: their gap is 2 × 11, their point at infinity is the last 1. Their Ramanujan bound on this curve is a side of the square.
- **`LeNonagone.lean`** · The three roots of x³ − 3x + 1 are the three pairs (1, 8), (2, 7), (4, 5); doubling turns from pair to pair, (x² − 2)³ − 3(x² − 2) + 1 = (x³ − 3x − 1)(x³ − 3x + 1), so three roots or none.
- **`LaCourbeDeOnze.lean`** · On Wiles's curve y² + y = x³ − x², the solutions go by pairs (y, −1 − y) around the empty centre −1/2; their gap is the number of empty places minus the places that carry a pair, and the point count is always five times an integer.

---

## Riemann (`riemann/`)

Lean 4 proofs on the Riemann zeta function read through the period-6 structure of the integers.

**Thesis: the continuation is the gap.** The plain sum Σ n⁻ˢ never reaches a zero (step 30); outside its
domain ζ is fixed by complex differentiability, not by a count (step 31). Once every block of six is closed
on its sixth place, kept as 6 and not written 0 (step 52), a sum of integers reaches the whole strip and
vanishes exactly where ζ does (steps 41–47). The question « where are the zeros? » was posed on an object
from which the turn had been removed. Start with [*La marche*](https://bastosfilipe.com/arc/dossiers/lire/La_marche_v0_8/):
three computations by hand, with the closure kept and with the closure written 0 (`figure/LaMarche.lean`).

Lean 4.32.0, Mathlib `81a5d257` (base: `yang-mills-group/OpenAI-YM-20261028`, revision `3456e5e`);
steps 36 and 37 (`riemann/leurs/`) compile on the objects of the Alpöge–Sernau proof
(`lsernau/grh-lean`, revision `72fead1`, Lean 4.35.0). No `sorry`; the only axioms are
`propext`, `Classical.choice` and `Quot.sound`, checked on every push.

## What is proved

The integers fall, on every block of six, into four classes by their relation to 2 and 3:
A (neither 2 nor 3 divides n: places 1 and 5), B (2 only: 2 and 4), C (3 only: 3), D (both: 6).

- **Step 52** · The axis is the address 6, not their 0: the four classes are defined on the address (`figure/Adresse.lean`, no modulo, no Mathlib); a number is on the axis exactly when the residue writes 0; on the axis the count of turns differs (12 is one turn and the place 6; the residue writes two turns and 0) · `Riemann52.the_axis_is_what_they_write_zero`
- **Step 40** · On 1…6T the counts are exactly 2T, 2T, T, T at every scale; every power of 10 sits at place 4 · `Riemann40.four_classes_per_block`
- **Step 50** · On 1…6T + 4 the counts are 2T + 1, 2T + 2, T + 1, T (hence 33…32, 33…33, 16…66, 16…66 from 4 to 10ᵏ) · `Riemann50.count_up_to_6T_plus_4`
- **Step 47** · The compensation is the count: A + B + C = 5 × D on every block · `Riemann47.compensation_is_class_count`
- **Steps 41–42** · With weights 1 on A, B, C and −5 on D, the partial sums of Σ w(n) n⁻ˢ converge for every Re s > 0 (Abel summation, bounded partial sums, no continuation) · `Riemann42.compensated_series_converges`
- **Steps 43–46** · The limit is (1 − 6¹⁻ˢ) ζ(s) for s ≠ 1; off Re s = 1 its zeros are exactly those of ζ (the identification of the limit uses the identity theorem) · `Riemann46.compensated_sum_tendsto_zeta`
- **Step 47** · Class A alone gives (1 − 2⁻ˢ)(1 − 3⁻ˢ) ζ(s); in 0 < Re s < 1, ζ, class A and the compensated sum have the same zeros · `Riemann47.strip_four_classes`
- **Step 49** · A sum carried by class A only, closed by 35 (on the block of 210, places 35 and 175 weigh −34), equals (1 − 35¹⁻ˢ)(1 − 2⁻ˢ)(1 − 3⁻ˢ) ζ(s) and has the zeros of ζ in the strip · `Riemann49.strip_rails_only`
- **Step 51** · Nine is the unique balanced closure: among closures divisible by 3, empty centre, axis of order 3 and four complete pairs hold for 9 only · `Riemann51.nine_unique_balanced_closure`
- **Step 48** · On 5, 7, 11, 13, 17, …, two neighbours always sum to 6 × (rank + 2): the sum advances by 6 at each step · `Riemann48.the_line`
- **Steps 7, 26, 30, 31** · What the received tools discard: Λ(35) = 0; (μ, Λ) does not separate 35ʳ⁺² from 55ʳ⁺²; the plain sum Σ n⁻ˢ never reaches a zero; outside its domain ζ is fixed by complex differentiability
- **Steps 36–37** (`riemann/leurs/`) · On the objects of their proof: their summation class sits at place 1 of the blocks of 6 and 24; their weight vanishes on products of distinct primes and on the squares that return to the class; products built on 5, 7 or 11 never enter it

This repository does not state that the zeros lie on Re s = ½, and it does not state the contrary. Alpöge's proof
(announced 20 November 2026, certified in Lean on 21 November 2026) certifies that statement inside the
construction, the continuation. Steps 36–37 compile, on its own code, that it is written with the same cuts
that posed the question. What is asked of the reader is a count, not an agreement.

## Reproduce

```sh
git clone https://github.com/yang-mills-group/OpenAI-YM-20261028.git
cd OpenAI-YM-20261028
git checkout --detach 3456e5e75cf8d4cd558955a5c7638fba2d68f464
lake exe cache get
python3 /path/to/this/repo/verifier_riemann.py .
```

The same check runs on every push (GitHub Actions, `riemann.yml`; `riemann-leurs.yml` for steps 36–37).

## Documents

- *La fonction zêta de Riemann dans la bande critique* (v0.4): the proof in the received language
- *Riemann par le tour de 6* (v0.4): the same proof in the language of the ARC corpus
- *L'énigme de Riemann fabriquée par l'outil* (v0.4): how each cut of the received tools posed the question

---

# Bastos.ARC · Riemann (français)

Preuves Lean 4 sur la fonction zêta de Riemann lue par la structure de période 6 des entiers. Sur chaque
tour de six, les entiers se rangent en quatre familles (les rails 1 et 5, la famille du 2, la famille du 3,
l'axe 6), qui comptent 2T, 2T, T, T sur T tours, à toute échelle. Rendre à l'axe le poids des cinq autres
places (2T + 2T + T = 5T) referme chaque tour : la somme refermée converge dans toute la bande et y a
exactement les zéros de ζ, comme la famille des rails seule, refermée par 35. Les étapes ci-dessus sont
toutes vertes. L'axe est l'adresse 6, gardée comme 6 et jamais écrite 0 (étape 52). Ce dépôt n'énonce pas que
les zéros sont sur la droite ½, ni le contraire : la preuve d'Alpöge certifie cet énoncé dans la construction,
le prolongement, et les étapes 36 et 37 compilent, sur son propre code, qu'elle est écrite avec les gestes
qui avaient posé la question. Thèse : le prolongement est le gap.

Idées, thèse et lectures : Filipe Bastos. Formalisation Lean et contrôles : avec Claude (Anthropic) et OpenAI Codex.


The complete ARC corpus (volumes, dossiers, the documents above): **https://bastosfilipe.com**

## Hodge and P vs NP (`hodge/`, `pnp/`)

Two chains in Lean alone, no Mathlib, Lean 4.32.0, checked on every push by `verifier_hodge_pnp.py`.

- **Hodge** · *La conjecture de Hodge, la preuve finale : le carré qu'on ne voit pas* · five steps and one aside (`hodge/`), 28 statements. Their diamond is a square of positions; of its two « symmetries » one is a mirror and the other a turn, the square of a quarter turn they never write (`Hodge3.serre_is_the_square_of_the_quarter_turn`), which survives only on the torus (`Hodge3.only_the_torus_keeps_the_quarter_turn`).
- **P vs NP** · *P contre NP, la preuve finale : la racine a deux faces* · ten steps (`pnp/`), 58 statements, none of them depending on `Classical.choice`. A root has two faces, told apart only by the count of turns (`Pnp1.a_root_has_two_faces`); the count says how many, not who (`Pnp2.the_count_does_not_give_the_address`); when there is no address, the third takes a player (`Pnp9.the_third_takes_three_players`).
