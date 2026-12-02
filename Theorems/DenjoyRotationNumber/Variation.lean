import Mathlib

/-!
# Variation sums over disjoint intervals (Euler, for Denjoy's theorem)
-/

open Set

namespace TuriMath.DenjoyRotationNumber

/-- Over finitely many intervals `[x i, y i]` in `[A, B]` with disjoint interiors, the sum of the
oscillations `|f (y i) - f (x i)|` is bounded by the variation of `f` on `[A, B]`. -/
lemma sum_le_eVariationOn {ι : Type*} [DecidableEq ι] (f : ℝ → ℝ) (s : Finset ι) (x y : ι → ℝ)
    (hxy : ∀ i ∈ s, x i < y i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i ≤ x j ∨ y j ≤ x i) :
    ∀ A B : ℝ, (∀ i ∈ s, A ≤ x i) → (∀ i ∈ s, y i ≤ B) →
      ∑ i ∈ s, ENNReal.ofReal |f (y i) - f (x i)| ≤ eVariationOn f (Icc A B) := by
  induction s using Finset.induction_on_max_value x with
  | empty => intros; simp
  | insert a s ha hmax ih =>
    intro A B hA hB
    rw [Finset.sum_insert ha]
    have hxa := hxy a (Finset.mem_insert_self a s)
    have hothers : ∀ j ∈ s, y j ≤ x a := by
      intro j hj
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      rcases hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hne with h | h
      · have := hmax j hj
        have := hxy j (Finset.mem_insert_of_mem hj)
        linarith
      · exact h
    have ih' := ih (fun i hi => hxy i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      A (x a) (fun i hi => hA i (Finset.mem_insert_of_mem hi)) hothers
    have hAa := hA a (Finset.mem_insert_self a s)
    have hBa := hB a (Finset.mem_insert_self a s)
    have t1 : ENNReal.ofReal |f (y a) - f (x a)| ≤ eVariationOn f (Icc (x a) B) := by
      have := eVariationOn.edist_le f (s := Icc (x a) B) ⟨le_rfl, by linarith⟩ ⟨hxa.le, hBa⟩
      rw [edist_comm, edist_dist, Real.dist_eq] at this
      exact this
    calc ENNReal.ofReal |f (y a) - f (x a)| + ∑ i ∈ s, ENNReal.ofReal |f (y i) - f (x i)|
        ≤ eVariationOn f (Icc A (x a)) + eVariationOn f (Icc (x a) B) := by
          rw [add_comm]; exact add_le_add ih' t1
      _ ≤ eVariationOn f (Icc A (x a) ∪ Icc (x a) B) :=
          eVariationOn.add_le_union f (fun u hu v hv => hu.2.trans hv.1)
      _ = eVariationOn f (Icc A B) := by
          rw [Icc_union_Icc_eq_Icc hAa (by linarith)]

/-- Periodic version: intervals of length `< 1` that are pairwise disjoint modulo `1`. -/
lemma sum_le_of_periodic {ι : Type*} [DecidableEq ι] (g : ℝ → ℝ) (hg : Function.Periodic g 1)
    (hfin : eVariationOn g (Icc 0 2) ≠ ⊤) (s : Finset ι) (x y : ι → ℝ)
    (hxy : ∀ i ∈ s, x i < y i) (hlen : ∀ i ∈ s, y i - x i < 1)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, ∀ u ∈ Icc (x i) (y i), ∀ v ∈ Icc (x j) (y j),
      u ≠ v + k) :
    ∑ i ∈ s, |g (y i) - g (x i)| ≤ (eVariationOn g (Icc 0 2)).toReal := by
  set x' : ι → ℝ := fun i => x i - ⌊x i⌋ with hx'
  set y' : ι → ℝ := fun i => y i - ⌊x i⌋ with hy'
  have hgx : ∀ i, g (x' i) = g (x i) := fun i => by
    have := hg.sub_int_mul_eq (x := x i) ⌊x i⌋; simp only [mul_one] at this; exact this
  have hgy : ∀ i, g (y' i) = g (y i) := fun i => by
    have := hg.sub_int_mul_eq (x := y i) ⌊x i⌋; simp only [mul_one] at this; exact this
  have key := sum_le_eVariationOn g s x' y' (fun i hi => by simp only [hx', hy']; linarith [hxy i hi])
    (fun i hi j hj hij => by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      set m := max (x' i) (x' j)
      apply hdisj i hi j hj hij (⌊x i⌋ - ⌊x j⌋) (m + ⌊x i⌋) _ (m + ⌊x j⌋) _ (by push_cast; ring)
      · constructor
        · have := le_max_left (x' i) (x' j); simp only [hx'] at this; linarith
        · have := max_le_iff.2 ⟨(show x' i ≤ y' i by simp only [hx', hy']; linarith [hxy i hi]),
            h1.le⟩
          simp only [hx', hy'] at this; linarith
      · constructor
        · have := le_max_right (x' i) (x' j); simp only [hx'] at this; linarith
        · have := max_le_iff.2 ⟨h2.le,
            (show x' j ≤ y' j by simp only [hx', hy']; linarith [hxy j hj])⟩
          simp only [hx', hy'] at this; linarith)
    0 2 (fun i _ => by simp only [hx']; linarith [Int.floor_le (x i)])
    (fun i hi => by simp only [hy']; linarith [Int.lt_floor_add_one (x i), hlen i hi])
  simp only [hgx, hgy] at key
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)] at key
  rw [← ENNReal.ofReal_toReal hfin] at key
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 key

/-- A continuous `1`-periodic function of bounded variation on `[0, 1)` has finite variation on
`[0, 2]`. -/
lemma eVariationOn_Icc_zero_two_ne_top (d : ℝ → ℝ) (hd : Function.Periodic d 1) (hc : Continuous d)
    (hbv : BoundedVariationOn d (Ico 0 1)) : eVariationOn d (Icc 0 2) ≠ ⊤ := by
  have h01 : eVariationOn d (Icc 0 1) = eVariationOn d (Ico 0 1) :=
    (eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hc.continuousWithinAt).symm
  have h12 : eVariationOn d (Icc 1 2) = eVariationOn d (Icc 0 1) := by
    have e1 : eVariationOn (d ∘ (· + 1)) (Icc 0 1) = eVariationOn d ((· + 1) '' Icc 0 1) :=
      eVariationOn.comp_eq_of_monotoneOn d (· + 1) (fun _ _ _ _ h => by simpa using h)
    have e2 : (d ∘ (· + 1)) = d := funext fun x => hd x
    rw [e2, Set.image_add_const_Icc] at e1
    norm_num at e1
    exact e1.symm
  have hu : eVariationOn d (Icc 0 2) = eVariationOn d (Icc 0 1) + eVariationOn d (Icc 1 2) := by
    rw [← eVariationOn.union d (s := Icc (0:ℝ) 1) (t := Icc (1:ℝ) 2) (x := (1:ℝ)) ⟨⟨zero_le_one, le_rfl⟩, fun _ h => h.2⟩
      ⟨⟨le_rfl, one_le_two⟩, fun _ h => h.1⟩, Icc_union_Icc_eq_Icc zero_le_one one_le_two]
  rw [hu, h12, h01]
  exact ENNReal.add_ne_top.2 ⟨hbv, hbv⟩

end TuriMath.DenjoyRotationNumber
