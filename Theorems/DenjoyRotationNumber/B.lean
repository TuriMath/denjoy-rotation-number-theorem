import Mathlib

/-!
# Denjoy's theorem on rotation number — statement B (Gauss)

Elementary phrasing: everything is said on the real line, through a lift `F : ℝ → ℝ` of the
circle map `f : ℝ/ℤ → ℝ/ℤ`. "Mod 1" is written out with an explicit integer `k`.

Mapping from the source quote to the Lean:

* "ƒ: S¹ → S¹ … of the circle" — `F : ℝ → ℝ` with `F (x + 1) = F x + 1` (`hper`): a degree-one
  lift of a circle map, S¹ = ℝ/ℤ. Every orientation-preserving circle homeomorphism has such a lift.
* "orientation-preserving diffeomorphism" — `Differentiable ℝ F` (`hdiff`) together with
  `0 < deriv F x` (`hpos`) and `hper`: then `F` is strictly increasing, a bijection of ℝ
  (it moves by exactly 1 over each unit interval) with differentiable inverse; so `f` is an
  orientation-preserving diffeomorphism of the circle.
* "rotation number θ = ρ(ƒ)" — `θ` with `(F^[n] 0) / n → θ` (`hrot`), the translation number
  `lim (Fⁿ(x) − x)/n` at `x = 0` (the limit exists and does not depend on `x`; taking it mod 1
  does not change irrationality).
* "θ … is irrational" — `Irrational θ` (`hirr`).
* "positive derivative ƒ′(x) > 0" — `hpos : ∀ x, 0 < deriv F x`.
* "that is a continuous function" — `hcont : Continuous (deriv F)`.
* "with bounded variation on the interval [0,1)" — `hbv : BoundedVariationOn (deriv F) (Set.Ico 0 1)`.
* "Then ƒ is topologically conjugate to the irrational rotation by θ" — `Conj F θ`: a lift `H`
  of a circle homeomorphism (`H` continuous, strictly increasing, `H (x + 1) = H x + 1`) with
  `H (F x) = H x + θ`, i.e. `h ∘ ƒ = R_θ ∘ h` on ℝ/ℤ. (A conjugacy to `R_θ` with θ irrational is
  automatically orientation-preserving, and the integer shift in the lifted equation is 0 because
  the translation number is a conjugacy invariant; so this is the same as a circle homeomorphism.)
* "every orbit is dense" — `OrbitsDense F`: for every start `x`, every target `y` and every
  `ε > 0` some forward iterate `F^[n] x` (n : ℕ) is within ε of `y` modulo an integer `k`.
* "every nontrivial interval I of the circle intersects its forward image ƒ°q(I), for some q > 0" —
  `NonWandering F`: for every open arc `(a, b)` with `a < b` there are `q > 0` and points
  `x, y ∈ (a, b)`, `k : ℤ`, with `F^[q] x = y + k`. (An arc with non-empty interior contains an open
  arc, and open arcs are themselves nontrivial intervals, so open arcs suffice.)
-/

namespace TuriMath.DenjoyRotationNumber.B

/-- (1) Topological conjugacy to the rotation by `θ`, written on lifts. -/
def Conj (F : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∃ H : ℝ → ℝ, Continuous H ∧ StrictMono H ∧ (∀ x, H (x + 1) = H x + 1) ∧
    ∀ x, H (F x) = H x + θ

/-- (2) Every forward orbit is dense in the circle ℝ/ℤ. -/
def OrbitsDense (F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, ∀ ε > 0, ∃ n : ℕ, ∃ k : ℤ, |F^[n] x - (y + k)| < ε

/-- (3) Every nontrivial arc `(a, b)` meets one of its forward images `ƒ^q (a, b)`, `q > 0`. -/
def NonWandering (F : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ q : ℕ, 0 < q ∧
    ∃ x y : ℝ, ∃ k : ℤ, a < x ∧ x < b ∧ a < y ∧ y < b ∧ F^[q] x = y + k

/-- Denjoy's theorem on rotation number. -/
def Statement : Prop :=
  ∀ (F : ℝ → ℝ) (θ : ℝ),
    (∀ x, F (x + 1) = F x + 1) →                                         -- hper
    Differentiable ℝ F →                                                 -- hdiff
    (∀ x, 0 < deriv F x) →                                               -- hpos
    Continuous (deriv F) →                                               -- hcont
    BoundedVariationOn (deriv F) (Set.Ico 0 1) →                         -- hbv
    Filter.Tendsto (fun n : ℕ => F^[n] 0 / n) Filter.atTop (nhds θ) →    -- hrot
    Irrational θ →                                                       -- hirr
    Conj F θ ∧ OrbitsDense F ∧ NonWandering F

/-! ## Sanity section: the hypotheses can all hold at once

Witness: the rotation `F x = x + √2`. -/

section Sanity

/-- The rotation lift by `c`. -/
def rot (c : ℝ) : ℝ → ℝ := fun x => x + c

lemma rot_iterate (c : ℝ) (n : ℕ) (x : ℝ) : (rot c)^[n] x = x + n * c := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [rot]; ring

lemma deriv_rot (c : ℝ) : deriv (rot c) = fun _ => 1 := by
  funext x
  unfold rot
  rw [deriv_add_const, deriv_id'']

example : ∀ x, rot √2 (x + 1) = rot √2 x + 1 := by intro x; simp [rot]; ring

example : Differentiable ℝ (rot √2) := by
  unfold rot; fun_prop

example : ∀ x, 0 < deriv (rot √2) x := by simp [deriv_rot]

example : Continuous (deriv (rot √2)) := by rw [deriv_rot]; exact continuous_const

example : BoundedVariationOn (deriv (rot √2)) (Set.Ico 0 1) := by
  rw [deriv_rot, BoundedVariationOn, eVariationOn.constant_on (by simp)]
  simp

example : Filter.Tendsto (fun n : ℕ => (rot √2)^[n] 0 / n) Filter.atTop (nhds √2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  rw [rot_iterate]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

example : Irrational √2 := irrational_sqrt_two

/-! ## Concrete checks -/

/-- For the rotation itself, conclusion (1) holds with `H = id`. -/
example : Conj (rot √2) √2 :=
  ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun _ => rfl⟩

/-- The rotation-number hypothesis singles out the right number: for `F x = x + 1/2`
the limit is `1/2`, which is rational, so Denjoy's hypothesis `Irrational θ` fails there. -/
example : Filter.Tendsto (fun n : ℕ => (rot (1/2))^[n] 0 / n) Filter.atTop (nhds (1/2)) ∧
    ¬ Irrational (1/2 : ℝ) := by
  refine ⟨?_, fun h => h ⟨1/2, by norm_num⟩⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  rw [rot_iterate]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

/-- For `F x = x + 1/2` (rational rotation number) conclusion (2) fails: the orbit of `0`
only visits `0` and `1/2` mod 1, so it never comes within `1/8` of `1/4`. -/
example : ¬ OrbitsDense (rot (1/2)) := by
  intro h
  obtain ⟨n, k, hk⟩ := h 0 (1/4) (1/8) (by norm_num)
  rw [rot_iterate, zero_add] at hk
  -- n/2 - 1/4 - k = (2n - 4k - 1)/4, an odd integer over 4, so its size is ≥ 1/4
  have hodd : (1 : ℝ) ≤ |((2 * n - 4 * k - 1 : ℤ) : ℝ)| := by
    have : (2 * (n : ℤ) - 4 * k - 1) ≠ 0 := by omega
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have : |(n : ℝ) * (1/2) - (1/4 + k)| = |((2 * n - 4 * k - 1 : ℤ) : ℝ)| / 4 := by
    rw [eq_div_iff (by norm_num), ← abs_of_pos (show (0:ℝ) < 4 by norm_num), ← abs_mul]
    congr 1; push_cast; ring
  rw [this] at hk
  linarith

/-- For the rotation by `1/2`, conclusion (3) holds with `q = 2` (`F^[2]` is translation by 1). -/
example : NonWandering (rot (1/2)) := by
  intro a b hab
  refine ⟨2, by norm_num, (a + b) / 2, (a + b) / 2, 1, by linarith, by linarith, by linarith,
    by linarith, ?_⟩
  rw [rot_iterate]; push_cast; ring

end Sanity

end TuriMath.DenjoyRotationNumber.B
