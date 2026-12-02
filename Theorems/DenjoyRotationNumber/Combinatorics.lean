import Mathlib
import Theorems.DenjoyRotationNumber.Reduction

/-!
# Closest returns and a pigeonhole bound (Euler, for Denjoy's theorem)
-/

open Set Function

namespace TuriMath.DenjoyRotationNumber

/-- `q` is a closest return of `θ` with partner `p`: `qθ` is closer to `p` than any earlier `iθ`
is to any integer. -/
def IsClosestReturn (θ : ℝ) (q : ℕ) (p : ℤ) : Prop :=
  0 < q ∧ ∀ i : ℕ, 0 < i → i < q → ∀ m : ℤ, |q * θ - p| < |i * θ - m|

lemma exists_closestReturn {θ : ℝ} (hθ : Irrational θ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ q p, IsClosestReturn θ q p ∧ |q * θ - p| < ε := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ p : ℤ, |n * θ - p| < ε := by
    obtain ⟨n, k, hnk⟩ := dense_nat_mul hθ (ε / 2) (half_pos hε)
    rw [abs_lt] at hnk
    refine ⟨n, ?_, k, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exfalso
        simp only [Nat.cast_zero, zero_mul] at hnk
        rcases lt_or_ge k 0 with hk | hk
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          linarith
        · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
      · exact hn
    · rw [abs_lt]; constructor <;> linarith
  classical
  let q := Nat.find hex
  obtain ⟨hq, p, hp⟩ := Nat.find_spec hex
  refine ⟨q, p, ⟨hq, fun i hi hiq m => ?_⟩, hp⟩
  have := Nat.find_min hex hiq
  push Not at this
  exact hp.trans_le (this hi m)

lemma exists_closestReturn_gt {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    ∃ q p, IsClosestReturn θ q p ∧ N < q ∧ |q * θ - p| < 1 / 2 := by
  -- every `n ≤ N` stays a positive distance from the integers
  have hpos : ∀ n : ℕ, 0 < n → 0 < |n * θ - round (n * θ)| := by
    intro n hn
    rw [abs_pos, sub_ne_zero]
    intro h
    exact (hθ.natCast_mul hn.ne') ⟨round (n * θ), by rw [h]; simp⟩
  classical
  let f : ℕ → ℝ := fun n => |n * θ - round (n * θ)|
  let S : Finset ℝ := insert (1 / 2) ((Finset.Icc 1 N).image f)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  set ε := S.min' hS with hεdef
  have hε0 : 0 < ε := by
    have hm := S.min'_mem hS
    rw [← hεdef] at hm
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; norm_num
    · obtain ⟨n, hn, hfn⟩ := Finset.mem_image.1 h
      rw [← hfn]; exact hpos n (Finset.mem_Icc.1 hn).1
  have hε1 : ε ≤ 1 / 2 := S.min'_le _ (Finset.mem_insert_self _ _)
  obtain ⟨q, p, hcr, hqp⟩ := exists_closestReturn hθ hε0 hε1
  refine ⟨q, p, hcr, ?_, hqp.trans_le hε1⟩
  by_contra hle
  push Not at hle
  have hmem : f q ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨q, Finset.mem_Icc.2 ⟨hcr.1, hle⟩, rfl⟩)
  have h1 : ε ≤ f q := S.min'_le _ hmem
  have h2 : f q ≤ |q * θ - p| := round_le (q * θ) p
  linarith

/-- Two intervals of length `≥ c` whose left ends have fractional parts within `c` meet mod `1`. -/
lemma meet_of_fract_close {x₁ y₁ x₂ y₂ c : ℝ} (h₁ : c ≤ y₁ - x₁) (h₂ : c ≤ y₂ - x₂)
    (hle : Int.fract x₁ ≤ Int.fract x₂) (hlt : Int.fract x₂ < Int.fract x₁ + c) :
    ∃ u ∈ Ioo x₂ y₂, ∃ v ∈ Ioo x₁ y₁, u = v + (⌊x₂⌋ - ⌊x₁⌋ : ℤ) := by
  set d := Int.fract x₂ - Int.fract x₁
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hdc : d < c := by simp only [d]; linarith
  refine ⟨x₂ + (c - d) / 2, ⟨by linarith, by linarith⟩, x₁ + d + (c - d) / 2,
    ⟨by linarith, by linarith⟩, ?_⟩
  have e1 := Int.floor_add_fract x₁
  have e2 := Int.floor_add_fract x₂
  simp only [d]; push_cast; linarith

/-- **Pigeonhole.** Finitely many intervals of length `≥ c > 0`, pairwise disjoint modulo `1`, number
at most `⌊1/c⌋ + 1`. -/
lemma card_le_of_disjoint_mod_one {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hlen : ∀ i ∈ s, c ≤ y i - x i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, ∀ u ∈ Ioo (x i) (y i), ∀ v ∈ Ioo (x j) (y j),
      u ≠ v + k) :
    s.card ≤ ⌊1 / c⌋₊ + 1 := by
  by_contra hcard
  push Not at hcard
  let box : ι → ℕ := fun i => ⌊Int.fract (x i) / c⌋₊
  have hmaps : MapsTo box s (Finset.range (⌊1 / c⌋₊ + 1)) := by
    intro i _
    simp only [Finset.coe_range, mem_Iio, box]
    have : Int.fract (x i) / c ≤ 1 / c :=
      div_le_div_of_nonneg_right (Int.fract_lt_one _).le hc.le
    exact Nat.lt_succ_of_le (Nat.floor_le_floor this)
  obtain ⟨i, hi, j, hj, hij, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using hcard) hmaps
  have hbox : ∀ l, (box l : ℝ) * c ≤ Int.fract (x l) ∧ Int.fract (x l) < (box l + 1) * c := by
    intro l
    have h0 : 0 ≤ Int.fract (x l) / c := div_nonneg (Int.fract_nonneg _) hc.le
    have a1 := Nat.floor_le h0
    have a2 := Nat.lt_floor_add_one (Int.fract (x l) / c)
    constructor
    · have := mul_le_mul_of_nonneg_right a1 hc.le
      rwa [div_mul_cancel₀ _ hc.ne'] at this
    · have := mul_lt_mul_of_pos_right a2 hc
      rwa [div_mul_cancel₀ _ hc.ne'] at this
  obtain ⟨bi1, bi2⟩ := hbox i
  obtain ⟨bj1, bj2⟩ := hbox j
  have hbij : (box i : ℝ) = box j := by exact_mod_cast hb
  rcases le_total (Int.fract (x i)) (Int.fract (x j)) with hle | hle
  · obtain ⟨u, hu, v, hv, huv⟩ := meet_of_fract_close (hlen i hi) (hlen j hj) hle
      (by rw [hbij] at bi1; nlinarith)
    exact hdisj j hj i hi (Ne.symm hij) _ u hu v hv huv
  · obtain ⟨u, hu, v, hv, huv⟩ := meet_of_fract_close (hlen j hj) (hlen i hi) hle
      (by rw [hbij] at bi2; nlinarith)
    exact hdisj i hi j hj hij _ u hu v hv huv

end TuriMath.DenjoyRotationNumber
