import Mathlib
import Theorems.DenjoyRotationNumber.A
import Theorems.DenjoyRotationNumber.B

/-!
# Denjoy's theorem on rotation number: A ↔ B (Euler)

The two statements are matched, never proved: each direction takes the other statement as a
hypothesis, builds the matching data (a `CircleDeg1Lift` and circle map from a real lift `F`, or a
real lift `F` from `f`; a lift `H` of a conjugating homeomorphism `h`, or a homeomorphism `h`
descended from `H`) and transports the three conclusions.
-/

open Function

namespace TuriMath.DenjoyRotationNumber

local notation "𝕋" => UnitAddCircle

section Helpers

lemma coe_eq_coe_iff (a b : ℝ) : (a : 𝕋) = (b : 𝕋) ↔ ∃ k : ℤ, a = b + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simp at hn; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simp; linarith⟩

lemma norm_coe_le (x : ℝ) : ‖(x : 𝕋)‖ ≤ |x| := by
  rw [AddCircle.norm_eq]
  simpa using round_le x 0

lemma iterate_coe {f : 𝕋 → 𝕋} {F : ℝ → ℝ} (hf : ∀ x : ℝ, f (x : 𝕋) = ((F x : ℝ) : 𝕋)) (n : ℕ)
    (x : ℝ) : f^[n] (x : 𝕋) = ((F^[n] x : ℝ) : 𝕋) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply, hf, ih]

lemma int_const (c : ℝ → ℝ) (hc : Continuous c) (hint : ∀ x, ∃ m : ℤ, c x = m) (x y : ℝ) :
    c x = c y := by
  have hd : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  exact isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn
    (fun z _ => by obtain ⟨m, hm⟩ := hint z; exact ⟨m, hm.symm⟩) (Set.mem_univ x) (Set.mem_univ y)

lemma exists_lift (h : 𝕋 ≃ₜ 𝕋) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ∀ x : ℝ, ((H x : ℝ) : 𝕋) = h (x : 𝕋) := by
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let g : C(ℝ, 𝕋) := ⟨fun x => h (x : 𝕋), by fun_prop⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, ((e:ℝ) : 𝕋) = g 0 := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨F, -, hF⟩ := (cov.existsUnique_continuousMap_lifts g 0 e he).exists
  exact ⟨F, F.continuous, fun x => congrFun hF x⟩

lemma add_int_of_add_one {H : ℝ → ℝ} (h1 : ∀ x, H (x + 1) = H x + 1) (j : ℤ) (x : ℝ) :
    H (x + j) = H x + j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => push_cast at ih ⊢; rw [← add_assoc, h1, ih]; ring
  | pred i ih =>
    have := h1 (x + (-(i:ℤ) - 1 : ℤ))
    push_cast at this ih ⊢
    have e : x + (-(i:ℝ) - 1) + 1 = x + -(i:ℝ) := by ring
    rw [e, ih] at this
    linarith

lemma exists_homeo {H : ℝ → ℝ} (hc : Continuous H) (hm : StrictMono H) (h1 : ∀ x, H (x + 1) = H x + 1) :
    ∃ h : 𝕋 ≃ₜ 𝕋, ∀ x : ℝ, h (x : 𝕋) = ((H x : ℝ) : 𝕋) := by
  have hp : Periodic (fun x : ℝ => ((H x : ℝ) : 𝕋)) 1 := fun x => by
    simp only [h1, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let g : 𝕋 → 𝕋 := hp.lift
  have hg : ∀ x : ℝ, g (x : 𝕋) = ((H x : ℝ) : 𝕋) := fun x => hp.lift_coe x
  have hgc : Continuous g := by
    have := (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.2
      (show Continuous (g ∘ ((↑) : ℝ → 𝕋)) from by
        have : g ∘ ((↑) : ℝ → 𝕋) = fun x => ((H x : ℝ) : 𝕋) := funext hg
        rw [this]; fun_prop)
    exact this
  have hinj : Injective g := by
    intro a b hab
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    have hab' : (((H x : ℝ)) : 𝕋) = ((H y : ℝ) : 𝕋) := by
      have := hab; simpa [hg] using this
    obtain ⟨k, hk⟩ := (coe_eq_coe_iff _ _).1 hab'
    have : H x = H (y + k) := by rw [add_int_of_add_one h1]; exact hk
    have := hm.injective this
    exact (coe_eq_coe_iff _ _).2 ⟨k, this⟩
  have hsurj : Surjective g := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hu : ∃ n : ℤ, H (n : ℝ) ≤ y := ⟨-(⌈|y - H 0|⌉), by
      have := add_int_of_add_one h1 (-(⌈|y - H 0|⌉)) 0
      simp only [zero_add] at this
      rw [this]
      have := Int.le_ceil |y - H 0|
      have := neg_abs_le (y - H 0)
      push_cast; linarith⟩
    have hv : ∃ n : ℤ, y ≤ H (n : ℝ) := ⟨⌈|y - H 0|⌉, by
      have := add_int_of_add_one h1 (⌈|y - H 0|⌉) 0
      simp only [zero_add] at this
      rw [this]
      have := Int.le_ceil |y - H 0|
      have := le_abs_self (y - H 0)
      linarith⟩
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    obtain ⟨t, ht⟩ := intermediate_value_univ (a : ℝ) b hc (show y ∈ Set.Icc (H a) (H b) from ⟨ha, hb⟩)
    exact ⟨(t : 𝕋), by rw [hg, ht]⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hgc), hg⟩

end Helpers


lemma rot_tendsto (F : CircleDeg1Lift) :
    Filter.Tendsto (fun n : ℕ => (⇑F)^[n] 0 / n) Filter.atTop (nhds F.translationNumber) := by
  have := F.tendsto_translation_number₀
  simpa [CircleDeg1Lift.coe_pow] using this

lemma B_to_A : B.Statement → A.Statement := by
  intro hB f F hf hdiff hpos hcont hbv hirr
  obtain ⟨⟨H, hHc, hHm, hH1, hHF⟩, hdense, hnw⟩ :=
    hB F F.translationNumber F.map_add_one hdiff hpos hcont hbv (rot_tendsto F) hirr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h, hh⟩ := exists_homeo hHc hHm hH1
    refine ⟨h, fun z => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hf, hh, hh, hHF, AddCircle.coe_add]
  · intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    show DenseRange _
    rw [Metric.denseRange_iff]
    intro w ε hε
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective w
    obtain ⟨n, k, hk⟩ := hdense x y ε hε
    refine ⟨n, ?_⟩
    rw [iterate_coe hf, dist_eq_norm, ← AddCircle.coe_sub]
    have e : ((y - F^[n] x : ℝ) : 𝕋) = ((y + k - F^[n] x : ℝ) : 𝕋) := by
      rw [coe_eq_coe_iff]; exact ⟨-k, by simp; ring⟩
    rw [e]
    refine lt_of_le_of_lt (norm_coe_le _) ?_
    rw [abs_sub_comm]
    simpa [add_comm] using hk
  · intro J hJ hint
    obtain ⟨z, hz⟩ := hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    have hsub : Set.Ioo (z - ε) (z + ε) ⊆ J := by
      rw [← Real.ball_eq_Ioo]; exact hball
    obtain ⟨q, hq, x, y, k, hx1, hx2, hy1, hy2, hxy⟩ := hnw (z - ε) (z + ε) (by linarith)
    refine ⟨q, hq, (y : 𝕋), ⟨(x : 𝕋), ⟨x, hsub ⟨hx1, hx2⟩, rfl⟩, ?_⟩, ⟨y, hsub ⟨hy1, hy2⟩, rfl⟩⟩
    rw [iterate_coe hf, hxy, coe_eq_coe_iff]
    exact ⟨k, rfl⟩

lemma k_eq_one {F H : ℝ → ℝ} {θ : ℝ} {k m : ℤ} (hHc : Continuous H) (hk : ∀ x, H (x + 1) = H x + k)
    (hm : ∀ x, H (F x) = H x + θ + m)
    (hrot : Filter.Tendsto (fun n : ℕ => F^[n] 0 / n) Filter.atTop (nhds θ))
    (hirr : Irrational θ) : k = 1 ∧ m = 0 := by
  set G : ℝ → ℝ := fun y => H y - k * y with hGdef
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hGp : Periodic G 1 := fun y => by simp only [hGdef, hk]; ring
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hGc.continuousOn
  have hGb : ∀ y, |G y| ≤ C := fun y => by
    have : G y = G (Int.fract y) := by
      rw [Int.fract, ← hGp.sub_int_mul_eq ⌊y⌋ (x := y)]; simp
    rw [this]
    simpa using hC (Int.fract y) ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have hiter : ∀ n : ℕ, H (F^[n] 0) = H 0 + n * (θ + m) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hm, ih]; push_cast; ring
  have t1 : Filter.Tendsto (fun n : ℕ => H (F^[n] 0) / n) Filter.atTop (nhds (θ + m)) := by
    have : Filter.Tendsto (fun n : ℕ => H 0 / n + (θ + m)) Filter.atTop (nhds (0 + (θ + m))) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hiter]; field_simp
  have t2 : Filter.Tendsto (fun n : ℕ => H (F^[n] 0) / n) Filter.atTop (nhds (k * θ)) := by
    have hg : Filter.Tendsto (fun n : ℕ => G (F^[n] 0) / n) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hGb _) (Nat.cast_nonneg n)
    have : Filter.Tendsto (fun n : ℕ => k * (F^[n] 0 / n) + G (F^[n] 0) / n) Filter.atTop
        (nhds (k * θ + 0)) := (hrot.const_mul _).add hg
    rw [add_zero] at this
    refine this.congr (fun n => ?_)
    simp only [hGdef]; ring
  have key := tendsto_nhds_unique t2 t1
  have hk1 : k = 1 := by
    by_contra hne
    have hne' : ((k : ℝ) - 1) ≠ 0 := by
      intro h; apply hne; exact_mod_cast sub_eq_zero.1 h
    apply hirr
    refine ⟨(m : ℚ) / ((k : ℚ) - 1), ?_⟩
    push_cast
    field_simp
    linarith
  subst hk1
  refine ⟨rfl, ?_⟩
  have : (m : ℝ) = 0 := by push_cast at key; linarith
  exact_mod_cast this

lemma A_to_B : A.Statement → B.Statement := by
  intro hA F θ hper hdiff hpos hcont hbv hrot hirr
  let Fm : CircleDeg1Lift := ⟨⟨F, (strictMono_of_deriv_pos hpos).monotone⟩, hper⟩
  have hτ : Fm.translationNumber = θ := tendsto_nhds_unique (rot_tendsto Fm) hrot
  have hp : Periodic (fun x : ℝ => ((F x : ℝ) : 𝕋)) 1 := fun x => by
    simp only [hper, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let f : 𝕋 → 𝕋 := hp.lift
  have hf : ∀ x : ℝ, f (x : 𝕋) = ((Fm x : ℝ) : 𝕋) := fun x => hp.lift_coe x
  obtain ⟨⟨h, hh⟩, hd, hnw⟩ := hA f Fm hf hdiff hpos hcont hbv (hτ ▸ hirr)
  rw [hτ] at hh
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hHc, hH⟩ := exists_lift h
    -- the lift shifts by an integer `k` over a period
    have hk0 : ∀ x, ∃ k : ℤ, H (x + 1) = H x + k := fun x => by
      apply (coe_eq_coe_iff _ _).1
      rw [hH, hH, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x, H (x + 1) = H x + k := by
      obtain ⟨k, hk⟩ := hk0 0
      refine ⟨k, fun x => ?_⟩
      have := int_const (fun x => H (x + 1) - H x) (by fun_prop)
        (fun x => by obtain ⟨j, hj⟩ := hk0 x; exact ⟨j, by linarith⟩) x 0
      rw [zero_add] at hk this
      linarith
    have hm0 : ∀ x, ∃ m : ℤ, H (F x) = H x + θ + m := fun x => by
      apply (coe_eq_coe_iff _ _).1
      have : ((F x : ℝ) : 𝕋) = f (x : 𝕋) := (hf x).symm
      rw [hH, ← show ((Fm x : ℝ) : 𝕋) = ((F x : ℝ) : 𝕋) from rfl, ← hf, hh, AddCircle.coe_add, hH]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x, H (F x) = H x + θ + m := by
      obtain ⟨m, hm⟩ := hm0 0
      refine ⟨m, fun x => ?_⟩
      have := int_const (fun x => H (F x) - H x - θ)
        (by have : Continuous F := hdiff.continuous
            fun_prop)
        (fun x => by obtain ⟨j, hj⟩ := hm0 x; exact ⟨j, by linarith⟩) x 0
      linarith
    obtain ⟨rfl, rfl⟩ := k_eq_one hHc hk hm hrot hirr
    have h1 : ∀ x, H (x + 1) = H x + 1 := by simpa using hk
    have hinj : Injective H := by
      intro x y hxy
      have : h (x : 𝕋) = h (y : 𝕋) := by rw [← hH, ← hH, hxy]
      obtain ⟨j, hj⟩ := (coe_eq_coe_iff _ _).1 (h.injective this)
      have e := add_int_of_add_one h1 j y
      rw [← hj, hxy] at e
      have : (j : ℝ) = 0 := by linarith
      rw [hj, show j = 0 by exact_mod_cast this]; simp
    have hmono : StrictMono H := by
      rcases hHc.strictMono_of_inj hinj with h' | h'
      · exact h'
      · exfalso
        have := h' (show (0:ℝ) < 1 by norm_num)
        have := h1 0
        simp at this
        linarith [h' (show (0:ℝ) < 0 + 1 by norm_num)]
    refine ⟨H, hHc, hmono, h1, fun x => ?_⟩
    simpa using hm x
  · intro x y ε hε
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 (hd (x : 𝕋)) (y : 𝕋) ε hε
    rw [iterate_coe hf, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hn
    have e2 : (⇑Fm)^[n] x = F^[n] x := rfl
    rw [e2] at hn
    simp only [inv_one, one_mul, mul_one] at hn
    refine ⟨n, -(round (y - F^[n] x)), ?_⟩
    have : F^[n] x - (y + ((-(round (y - F^[n] x)) : ℤ) : ℝ)) =
        -(y - F^[n] x - round (y - F^[n] x)) := by push_cast; ring
    rw [this, abs_neg]
    exact hn
  · intro a b hab
    obtain ⟨q, hq, z, ⟨_, ⟨x, hx, rfl⟩, hxz⟩, ⟨y, hy, hyz⟩⟩ := hnw (Set.Ioo a b)
      Set.ordConnected_Ioo (by rw [interior_Ioo]; exact Set.nonempty_Ioo.2 hab)
    refine ⟨q, hq, x, y, ?_⟩
    rw [iterate_coe hf, ← hyz] at hxz
    obtain ⟨k, hk⟩ := (coe_eq_coe_iff _ _).1 hxz
    exact ⟨k, hx.1, hx.2, hy.1, hy.2, hk⟩

/-- The two independently written statements of Denjoy's theorem on rotation number agree. -/
theorem equiv : A.Statement ↔ B.Statement := ⟨A_to_B, B_to_A⟩

end TuriMath.DenjoyRotationNumber
