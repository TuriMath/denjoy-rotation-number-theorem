import Mathlib
import Theorems.DenjoyRotationNumber.Variation

/-!
# Denjoy's inequality (Euler)

For a `C¹` lift `F` with `F' ≥ m > 0`, `F'` `1`-periodic with variation `W` on `[0, 2]`: if the
intervals `F^i [lo, hi]`, `0 ≤ i < q`, have length `< 1` and are pairwise disjoint modulo `1`, then
`log (F^q)'` oscillates by at most `W / m` on `[lo, hi]`.
-/

open Set Function

namespace TuriMath.DenjoyRotationNumber

lemma hasDerivAt_iterate {F : ℝ → ℝ} (hdiff : Differentiable ℝ F) (n : ℕ) (x : ℝ) :
    HasDerivAt (F^[n]) (∏ i ∈ Finset.range n, deriv F (F^[i] x)) x := by
  induction n with
  | zero => simpa using hasDerivAt_id x
  | succ n ih =>
    rw [iterate_succ', Finset.prod_range_succ, mul_comm]
    exact (hdiff (F^[n] x)).hasDerivAt.comp x ih

lemma deriv_iterate_eq {F : ℝ → ℝ} (hdiff : Differentiable ℝ F) (n : ℕ) (x : ℝ) :
    deriv (F^[n]) x = ∏ i ∈ Finset.range n, deriv F (F^[i] x) :=
  (hasDerivAt_iterate hdiff n x).deriv

lemma deriv_periodic {F : ℝ → ℝ} (hper : ∀ x, F (x + 1) = F x + 1) :
    Periodic (deriv F) 1 := fun x => by
  have h1 : deriv (fun y => F (y + 1)) x = deriv F (x + 1) := deriv_comp_add_const _ _ _
  have h2 : (fun y => F (y + 1)) = fun y => F y + 1 := funext hper
  rw [h2, deriv_add_const] at h1
  exact h1.symm

lemma abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have k1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [sub_div, div_self hb0.ne']; exact this
  have k2 : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [sub_div, div_self ha0.ne']; exact this
  have e1 : (a - b) / b ≤ |a - b| / m :=
    (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hb)
  have e2 : (b - a) / a ≤ |a - b| / m := by
    rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (le_abs_self _) ha0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm ha)
  rw [abs_le]; constructor <;> linarith

/-- **Denjoy's inequality.** -/
lemma denjoy_ineq {F : ℝ → ℝ} (hdiff : Differentiable ℝ F) (hmono : StrictMono F)
    (hper : ∀ x, F (x + 1) = F x + 1) {m : ℝ} (hm : 0 < m) (hmF : ∀ x, m ≤ deriv F x)
    (hfin : eVariationOn (deriv F) (Icc 0 2) ≠ ⊤) {q : ℕ} {ξ η : ℝ} (hξη : ξ < η)
    (hlen : ∀ i < q, F^[i] η - F^[i] ξ < 1)
    (hdisj : ∀ i < q, ∀ j < q, i ≠ j → ∀ k : ℤ, ∀ u ∈ Icc (F^[i] ξ) (F^[i] η),
      ∀ v ∈ Icc (F^[j] ξ) (F^[j] η), u ≠ v + k) :
    |Real.log (deriv (F^[q]) ξ) - Real.log (deriv (F^[q]) η)| ≤
      (eVariationOn (deriv F) (Icc 0 2)).toReal / m := by
  have hpos : ∀ x, 0 < deriv F x := fun x => hm.trans_le (hmF x)
  rw [deriv_iterate_eq hdiff, deriv_iterate_eq hdiff,
    Real.log_prod (fun i _ => (hpos _).ne'), Real.log_prod (fun i _ => (hpos _).ne'),
    ← Finset.sum_sub_distrib]
  have hsum := sum_le_of_periodic (deriv F) (deriv_periodic hper) hfin (Finset.range q)
    (fun i => F^[i] ξ) (fun i => F^[i] η)
    (fun i _ => (hmono.iterate i) hξη)
    (fun i hi => hlen i (Finset.mem_range.1 hi))
    (fun i hi j hj hij => hdisj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij)
  calc |∑ i ∈ Finset.range q, (Real.log (deriv F (F^[i] ξ)) - Real.log (deriv F (F^[i] η)))|
      ≤ ∑ i ∈ Finset.range q, |Real.log (deriv F (F^[i] ξ)) - Real.log (deriv F (F^[i] η))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range q, |deriv F (F^[i] η) - deriv F (F^[i] ξ)| / m := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_sub_comm (deriv F (F^[i] η))]
        exact abs_log_sub_log_le hm (hmF _) (hmF _)
    _ = (∑ i ∈ Finset.range q, |deriv F (F^[i] η) - deriv F (F^[i] ξ)|) / m := by
        rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hsum hm.le

end TuriMath.DenjoyRotationNumber
