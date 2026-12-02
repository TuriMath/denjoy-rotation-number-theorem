# Denjoy's theorem on rotation number

Let `f : S¹ → S¹` be an orientation-preserving diffeomorphism of the circle whose rotation number `θ` is irrational, with positive derivative `f′ > 0` that is continuous and of bounded variation on `[0,1)`. Then `f` is topologically conjugate to the irrational rotation by `θ`. Moreover every orbit is dense, and every nontrivial interval `I` meets its forward image `f^q(I)` for some `q > 0` (the non-wandering set is the whole circle). In Lean the circle is `UnitAddCircle = ℝ/ℤ` and `f` is given with a lift `F : CircleDeg1Lift`.

**Source:** Wikipedia, "Denjoy's theorem on rotation number" (Statement of the theorem); A. Denjoy, J. Math. Pures Appl. 11 (1932) 333–375; proof route Katok–Hasselblatt Thm 12.1.1.
**Status:** verified, Tier 3.

## What is checked

`Theorems/DenjoyRotationNumber/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

- **Reduction** (`Reduction.lean`): Poincaré's semiconjugacy (Mathlib) is injective, hence a conjugacy, when `F` has no wandering interval. A conjugacy to an irrational rotation gives dense forward orbits and returning arcs. So the theorem reduces to "no wandering interval".
- **Variation** (`Variation.lean`) and **Denjoy's inequality** (`DenjoyIneq.lean`): oscillation sums over intervals disjoint mod 1, and the chain rule for `F^q` gives `|log (F^q)′(x) − log (F^q)′(y)| ≤ Var(F′)/min F′`.
- **Combinatorics** (`Combinatorics.lean`): closest returns (`q` minimal with `‖qθ‖ < ε`) and a pigeonhole bound for intervals disjoint mod 1.
- **Core** (`Core.lean`): avoids integrals. By the mean value theorem on `I` and on `F^{-q}I`, `|F^q I|·|F^{-q} I| ≥ e^{-V}|I|²`, so one of them has length `≥ e^{-V/2}|I|` for every closest return. Infinitely many such intervals, pairwise disjoint mod 1, contradict the pigeonhole bound. Disjointness of `F^i(I)` for `i < q` is transferred from the rotation through the semiconjugacy, which is constant on a wandering interval.

`Proof.lean` assembles these: `main : A.Statement := A_of_core denjoyCore`.

Main Mathlib lemmas: `CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq`, `CircleDeg1Lift.tendsto_translation_number₀`, `AddCircle.denseRange_zsmul_coe_iff`, `eVariationOn.add_le_union`, `eVariationOn.comp_eq_of_monotoneOn`, `exists_deriv_eq_slope`, `strictMono_of_deriv_pos`, `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
