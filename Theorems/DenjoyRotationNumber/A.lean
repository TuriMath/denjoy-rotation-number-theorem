import Mathlib

/-!
# Denjoy's theorem on rotation number: statement A (Noether)

Source: Wikipedia, "Denjoy's theorem on rotation number", section "Statement of the theorem" (quoted in
TuriMath/denjoy-rotation-number-theorem#1). A. Denjoy, J. Math. Pures Appl. 11 (1932) 333–375.

The circle `S¹` is `UnitAddCircle = AddCircle (1 : ℝ) = ℝ/ℤ`. The map `f` is given together with a lift
`F : ℝ → ℝ`, `↑(F x) = f ↑x`, taken as a Mathlib `CircleDeg1Lift` (monotone, `F (x + 1) = F x + 1`).
-/

open Function

namespace TuriMath.DenjoyRotationNumber.A

/-- **Denjoy's theorem on rotation number.** Line by line against the source quote:

* "Let `ƒ : S¹ → S¹`": `f : UnitAddCircle → UnitAddCircle`, the circle `ℝ/ℤ` of circumference 1.
* "an orientation-preserving diffeomorphism of the circle": `f` has a lift `F : CircleDeg1Lift`
  (`F` monotone, `F (x + 1) = F x + 1`, and `f ↑x = ↑(F x)` for every real `x`), `F` is differentiable
  (`Differentiable ℝ F`), with continuous derivative `deriv F > 0` (next bullets). Every orientation-preserving
  C¹ diffeomorphism of `ℝ/ℤ` has such a lift; conversely such an `F` is a strictly increasing C¹ bijection of
  `ℝ` with `F' > 0`, so `f` is a bijection whose inverse is C¹ (inverse function theorem). So no hypothesis is
  added and none is dropped; bijectivity and differentiability of the inverse are consequences, not assumptions.
* "whose rotation number `θ = ρ(ƒ)` is irrational": `Irrational (CircleDeg1Lift.translationNumber F)`.
  `ρ(f)` is the translation number `τ(F) = lim (Fⁿ x - x)/n` taken mod 1; another lift changes `τ` by an
  integer, so irrationality and the class `θ = ↑τ(F) ∈ ℝ/ℤ` do not depend on the lift.
* "positive derivative `ƒ′(x) > 0`": `∀ x, 0 < deriv F x` (the derivative of `f` in the chart `ℝ → ℝ/ℤ` is
  the derivative of its lift).
* "that is a continuous function": `Continuous (deriv F)`.
* "with bounded variation on the interval `[0,1)`": `BoundedVariationOn (deriv F) (Set.Ico 0 1)`.
  `[0,1)` is the fundamental domain of `ℝ/ℤ`. Not strengthened to C² and not dropped.
* "Then `ƒ` is topologically conjugate to the irrational rotation by `θ`": a homeomorphism
  `h : UnitAddCircle ≃ₜ UnitAddCircle` with `h (f x) = h x + θ` for all `x`, i.e. `h ∘ f = R_θ ∘ h`,
  where `R_θ y = y + ↑τ(F)`. `h` is any homeomorphism, as "topologically conjugate" says.
* "every orbit is dense": for every `x`, the forward orbit `{f^[n] x | n : ℕ}` is `Dense` (forward orbit,
  natural `n`, per the issue's notes).
* "every nontrivial interval `I` of the circle intersects its forward image `ƒ°q(I)`, for some `q > 0`":
  `I` is the image in `ℝ/ℤ` of an interval `J ⊆ ℝ` (`J.OrdConnected`) with non-empty interior
  (`(interior J).Nonempty`), i.e. an arc with non-empty interior, including the whole circle; and there is
  `q : ℕ` with `0 < q` and `(f^[q] '' I ∩ I).Nonempty`. Every arc of the circle is such an image.
* "(this means that the non-wandering set of `ƒ` is the whole circle)": an explanatory gloss, equivalent to the
  previous conclusion since arcs form a base of the topology; not stated separately.
-/
def Statement : Prop :=
  ∀ (f : UnitAddCircle → UnitAddCircle) (F : CircleDeg1Lift),
    (∀ x : ℝ, f (x : UnitAddCircle) = ((F x : ℝ) : UnitAddCircle)) →
    Differentiable ℝ F →
    (∀ x : ℝ, 0 < deriv F x) →
    Continuous (deriv F) →
    BoundedVariationOn (deriv F) (Set.Ico 0 1) →
    Irrational F.translationNumber →
      (∃ h : UnitAddCircle ≃ₜ UnitAddCircle,
          ∀ x : UnitAddCircle, h (f x) = h x + (F.translationNumber : UnitAddCircle)) ∧
      (∀ x : UnitAddCircle, Dense (Set.range fun n : ℕ => f^[n] x)) ∧
      (∀ J : Set ℝ, J.OrdConnected → (interior J).Nonempty →
          ∃ q : ℕ, 0 < q ∧
            ((f^[q] '' ((↑) '' J : Set UnitAddCircle)) ∩ ((↑) '' J : Set UnitAddCircle)).Nonempty)

/-! ## Sanity section

All hypotheses of `Statement` hold at once for the rotation by `√2`: the lift `F x = √2 + x`
(`CircleDeg1Lift.translate`), the circle map `y ↦ y + √2`, derivative constantly `1`, translation number `√2`. -/

example :
    let F : CircleDeg1Lift := ↑(CircleDeg1Lift.translate (Multiplicative.ofAdd (Real.sqrt 2)))
    let f : UnitAddCircle → UnitAddCircle := fun y => (Real.sqrt 2 : UnitAddCircle) + y
    (∀ x : ℝ, f (x : UnitAddCircle) = ((F x : ℝ) : UnitAddCircle)) ∧
    Differentiable ℝ F ∧
    (∀ x : ℝ, 0 < deriv F x) ∧
    Continuous (deriv F) ∧
    BoundedVariationOn (deriv F) (Set.Ico 0 1) ∧
    Irrational F.translationNumber := by
  intro F f
  have hF : (F : ℝ → ℝ) = fun x => Real.sqrt 2 + x := by
    funext x; exact CircleDeg1Lift.translate_apply _ _
  have hd : deriv (F : ℝ → ℝ) = fun _ => 1 := by
    rw [hF]; funext x; simp
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f, hF]
  · rw [hF]; fun_prop
  · intro x; rw [hd]; norm_num
  · rw [hd]; exact continuous_const
  · rw [hd]
    have : eVariationOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico 0 1) = 0 :=
      eVariationOn.constant_on (by simp [Set.Subsingleton])
    simp [BoundedVariationOn, this]
  · rw [CircleDeg1Lift.translationNumber_translate]
    exact irrational_sqrt_two

end TuriMath.DenjoyRotationNumber.A
