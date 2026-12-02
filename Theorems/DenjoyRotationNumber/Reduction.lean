import Mathlib
import Theorems.DenjoyRotationNumber.B
import Theorems.DenjoyRotationNumber.Equiv

/-!
# Denjoy's theorem: reduction to "no wandering interval" (Euler)

Statement-independent topology/dynamics used by the proof of `Theorems/DenjoyRotationNumber/Proof.lean`:

* `dense_nat_mul`: for irrational `θ`, the numbers `n θ` (`n : ℕ`) are dense mod 1.
* `orbitsDense_nonWandering_of_conj`: a conjugacy to the irrational rotation gives dense forward
  orbits and the interval-returns property.
-/

open Function

namespace TuriMath.DenjoyRotationNumber

lemma dense_nat_mul {θ : ℝ} (hθ : Irrational θ) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (k : ℤ), |(n : ℝ) * θ - (t + k)| < δ := by
  have h1 : DenseRange (· • (θ : UnitAddCircle) : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using hθ)
  have h2 : DenseRange (· • (θ : UnitAddCircle) : ℕ → UnitAddCircle) :=
    denseRange_zsmul_iff_nsmul.1 h1
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 h2 (t : UnitAddCircle) δ hδ
  refine ⟨n, -(round (t - n * θ)), ?_⟩
  have e : (t : UnitAddCircle) - n • (θ : UnitAddCircle) = ((t - n * θ : ℝ) : UnitAddCircle) := by
    simp
  rw [dist_eq_norm, e, AddCircle.norm_eq] at hn
  simp only [inv_one, one_mul, mul_one] at hn
  have : (n : ℝ) * θ - (t + ((-(round (t - n * θ)) : ℤ) : ℝ)) =
      -(t - n * θ - round (t - n * θ)) := by push_cast; ring
  rw [this, abs_neg]
  exact hn

lemma conj_iterate {F H : ℝ → ℝ} {θ : ℝ} (hF : ∀ x, H (F x) = H x + θ) (n : ℕ) (x : ℝ) :
    H (F^[n] x) = H x + n * θ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih, hF]; push_cast; ring

lemma orbitsDense_of_conj {F H : ℝ → ℝ} {θ : ℝ} (hθ : Irrational θ) (hm : StrictMono H)
    (h1 : ∀ x, H (x + 1) = H x + 1) (hF : ∀ x, H (F x) = H x + θ) : B.OrbitsDense F := by
  intro x y ε hε
  have hp : 0 < H (y + ε) - H y := by linarith [hm (show y < y + ε by linarith)]
  have hq : 0 < H y - H (y - ε) := by linarith [hm (show y - ε < y by linarith)]
  obtain ⟨n, k, hnk⟩ := dense_nat_mul hθ (H y - H x) (lt_min hp hq)
  refine ⟨n, k, ?_⟩
  have e := conj_iterate hF n x
  have ek := add_int_of_add_one h1 k y
  have ek1 := add_int_of_add_one h1 k (y + ε)
  have ek2 := add_int_of_add_one h1 k (y - ε)
  rw [abs_lt] at hnk ⊢
  have a1 := min_le_left (H (y + ε) - H y) (H y - H (y - ε))
  have a2 := min_le_right (H (y + ε) - H y) (H y - H (y - ε))
  have l1 : H (y + k - ε) < H (F^[n] x) := by
    rw [show y + k - ε = (y - ε) + k by ring, ek2, e]; linarith
  have l2 : H (F^[n] x) < H (y + k + ε) := by
    rw [show y + k + ε = (y + ε) + k by ring, ek1, e]; linarith
  have := hm.lt_iff_lt.1 l1
  have := hm.lt_iff_lt.1 l2
  constructor <;> linarith

lemma nonWandering_of_orbitsDense {F : ℝ → ℝ} (hd : B.OrbitsDense F) : B.NonWandering F := by
  intro a b hab
  set h := min ((b - a) / 2) (1 / 4) with hh
  have hh0 : 0 < h := lt_min (by linarith) (by norm_num)
  have hh1 : h ≤ (b - a) / 2 := min_le_left _ _
  have hh2 : h ≤ 1 / 4 := min_le_right _ _
  set c := (a + b) / 2 with hc
  obtain ⟨n, k, hn⟩ := hd c (c + h / 2) (h / 4) (by linarith)
  rw [abs_lt] at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [iterate_zero, id_eq] at hn
    obtain ⟨hn1, hn2⟩ := hn
    rcases lt_or_ge k 0 with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  refine ⟨n, Nat.pos_of_ne_zero hn0, c, F^[n] c - k, k, by linarith, by linarith, ?_, ?_, by ring⟩
  · obtain ⟨hn1, hn2⟩ := hn; linarith
  · obtain ⟨hn1, hn2⟩ := hn; linarith

lemma orbitsDense_nonWandering_of_conj {F : ℝ → ℝ} {θ : ℝ} (hθ : Irrational θ)
    (hc : B.Conj F θ) : B.OrbitsDense F ∧ B.NonWandering F := by
  obtain ⟨H, -, hm, h1, hF⟩ := hc
  have := orbitsDense_of_conj hθ hm h1 hF
  exact ⟨this, nonWandering_of_orbitsDense this⟩

/-- A wandering interval of a circle lift `F`: a nondegenerate interval whose forward images are
pairwise disjoint modulo `1`. -/
def WanderingInterval (F : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∀ i j : ℕ, i < j → ∀ k : ℤ, ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b,
    F^[i] u ≠ F^[j] v + k

/-- **Reduction.** If a continuous degree-one lift `F` with irrational translation number has no
wandering interval, then it is conjugate to the rotation (Poincaré's semiconjugacy is injective). -/
theorem conj_of_noWandering (F : CircleDeg1Lift) (hmono : StrictMono F) (hcont : Continuous F)
    (hirr : Irrational F.translationNumber) (hnw : ¬ WanderingInterval F) :
    B.Conj F F.translationNumber := by
  set τ := F.translationNumber with hτ
  have hFb : Bijective F := ⟨hmono.injective, F.continuous_iff_surjective.1 hcont⟩
  let T : CircleDeg1Lift := ↑(CircleDeg1Lift.translate (Multiplicative.ofAdd τ))
  have hT : ∀ x, T x = τ + x := fun x => CircleDeg1Lift.translate_apply _ _
  have hTb : Bijective T := by
    have : (⇑T) = fun x => τ + x := funext hT
    rw [this]; exact ⟨add_right_injective τ, fun y => ⟨y - τ, by simp⟩⟩
  obtain ⟨φ, hφ⟩ := CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq hFb hTb
    (by rw [CircleDeg1Lift.translationNumber_translate])
  have hsc : ∀ x, φ (F x) = φ x + τ := fun x => by
    have := hφ x
    rw [hT] at this
    rw [this]; ring
  have hit : ∀ (n : ℕ) x, φ (F^[n] x) = φ x + n * τ := fun n x => conj_iterate hsc n x
  have key : ∀ x y, x < y → φ x = φ y → WanderingInterval F := by
    intro x y hlt hxy
    refine ⟨x, y, hlt, fun i j hij k u hu v hv heq => ?_⟩
    have hconst : ∀ z ∈ Set.Ioo x y, φ z = φ x := fun z hz =>
      le_antisymm (hxy ▸ φ.monotone hz.2.le) (φ.monotone hz.1.le)
    have h1 := hit i u
    have h2 := hit j v
    have h3 : φ (F^[j] v + k) = φ (F^[j] v) + k := CircleDeg1Lift.map_add_int φ (F^[j] v) k
    rw [heq, h3, h2, hconst u hu, hconst v hv] at h1
    have h4 : ((j - i : ℕ) : ℝ) * τ = -k := by
      rw [Nat.cast_sub hij.le]; linarith
    have hne0 : ((j - i : ℕ) : ℝ) ≠ 0 := by
      have : 0 < j - i := Nat.sub_pos_of_lt hij
      positivity
    apply hirr
    refine ⟨-(k : ℚ) / ((j - i : ℕ) : ℚ), ?_⟩
    push_cast at h4 hne0 ⊢
    rw [Nat.cast_sub hij.le] at h4 hne0 ⊢
    field_simp
    linarith
  have hinj : Injective φ := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hnw (key x y hlt hxy)
    · exact hnw (key y x hlt hxy.symm)
  have hsm : StrictMono φ := (CircleDeg1Lift.strictMono_iff_injective φ).2 hinj
  have hdr : DenseRange φ := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    obtain ⟨n, k, hnk⟩ := dense_nat_mul hirr (y - φ 0) hε
    refine ⟨F^[n] 0 + ((-k : ℤ) : ℝ), ?_⟩
    rw [Real.dist_eq, CircleDeg1Lift.map_add_int, hit]
    have : |y - (φ 0 + n * τ + ((-k : ℤ) : ℝ))| = |(n : ℝ) * τ - (y - φ 0 + k)| := by
      rw [← abs_neg]; congr 1; push_cast; ring
    rw [this]; simpa [zero_add] using hnk
  have hc : Continuous φ := φ.monotone.continuous_of_denseRange hdr
  exact ⟨φ, hc, hsm, φ.map_add_one, hsc⟩

/-- **The analytic core of Denjoy's theorem** (Denjoy 1932): a `C¹` circle diffeomorphism lift with
`F' > 0` of bounded variation and irrational translation number has no wandering interval. -/
def DenjoyCore : Prop :=
  ∀ F : CircleDeg1Lift, Differentiable ℝ F → (∀ x, 0 < deriv F x) → Continuous (deriv F) →
    BoundedVariationOn (deriv F) (Set.Ico 0 1) → Irrational F.translationNumber →
      ¬ WanderingInterval F

/-- Everything in Denjoy's theorem except the no-wandering-interval argument. -/
theorem B_of_core (hcore : DenjoyCore) : B.Statement := by
  intro F θ hper hdiff hpos hcont hbv hrot hirr
  let Fm : CircleDeg1Lift := ⟨⟨F, (strictMono_of_deriv_pos hpos).monotone⟩, hper⟩
  have hτ : Fm.translationNumber = θ := tendsto_nhds_unique (rot_tendsto Fm) hrot
  have hnw : ¬ WanderingInterval Fm := hcore Fm hdiff hpos hcont hbv (hτ ▸ hirr)
  have hconj : B.Conj F θ := by
    have := conj_of_noWandering Fm (strictMono_of_deriv_pos hpos) hdiff.continuous (hτ ▸ hirr) hnw
    rwa [hτ] at this
  obtain ⟨hd, hw⟩ := orbitsDense_nonWandering_of_conj hirr hconj
  exact ⟨hconj, hd, hw⟩

/-- Denjoy's theorem on rotation number follows from its analytic core. -/
theorem A_of_core (hcore : DenjoyCore) : A.Statement := equiv.2 (B_of_core hcore)

end TuriMath.DenjoyRotationNumber
