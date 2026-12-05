# Busemann's theorem

**Statement.** If K is an origin-symmetric convex body in ℝⁿ (n ≥ 2), its intersection body IK, the star body whose radial function in direction u is the (n−1)-dimensional volume of K ∩ u⊥, is convex.

**Source.** J. Kim, V. Yaskin, A. Zvavitch, *The geometry of p-convex intersection bodies*, arXiv:1006.1546, Theorem 1; originally H. Busemann, *Proc. Natl. Acad. Sci. USA* 35 (1949), 27–31. Item "Busemann's theorem" of the 1000+ theorems list. First proof in Lean, as far as our search found.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/Busemann/A.lean`](Theorems/Busemann/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/Busemann/B.lean`](Theorems/Busemann/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/Busemann/Equiv.lean`](Theorems/Busemann/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/Busemann/Proof.lean`](Theorems/Busemann/Proof.lean) | The proof of the theorem |
| [`data/tasks/Busemann.json`](data/tasks/Busemann.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Convexity is checked on the 2-plane P through the two given points. On P, the profile A(p) = vol(K ∩ (Jp + P⊥)) (J the right-angle rotation of P) has A^(1/(n−2)) concave on its support by the Brunn–Minkowski inequality on P⊥, and by Fubini (B2) the radial function of IK in direction u is the integral of A along the line through u. Busemann's planar lemma (B3, the Kim–Yaskin–Zvavitch mass-transport proof) then makes the region convex.

| Lemma file | Content |
|---|---|
| `Theorems/Busemann/Lemmas/TauCeti/`, `B1.lean` | Prékopa–Leindler, Brunn–Minkowski and Brunn's section concavity, ported from [TauCeti](https://github.com/TauCetiProject/TauCeti) (Apache-2.0, attribution in each file header) |
| `B2.lean` | Fubini on u⊥ = P⊥ ⊕ ℝ·Ju |
| `B3Ineq.lean`, `B3Transport.lean`, `B3.lean` | Busemann's planar lemma |
| `Proof.lean` | The assembly |

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
