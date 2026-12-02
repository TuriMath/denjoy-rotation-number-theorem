import Mathlib
import Theorems.DenjoyRotationNumber.DenjoyIneq
import Theorems.DenjoyRotationNumber.Combinatorics

/-!
# Denjoy's theorem: no wandering interval (Euler)

Katok–Hasselblatt Thm 12.1.1, in the form: for a closest return `q`, the product
`|F^q I| · |F^{-q} I|` is bounded below by `e^{-V} |I|²` (Denjoy's inequality plus the mean value
theorem), so one of `F^{±q} I` has length `≥ e^{-V/2}|I|`; infinitely many such intervals, pairwise
disjoint mod 1, contradict the pigeonhole bound.
-/

open Set Function

namespace TuriMath.DenjoyRotationNumber

lemma CircleDeg1Lift.iterate_add_int' (F : CircleDeg1Lift) (n : ℕ) (x : ℝ) (k : ℤ) :
    F^[n] (x + k) = F^[n] x + k := by
  have := (F ^ n).map_add_int x k
  rwa [CircleDeg1Lift.coe_pow] at this

lemma exists_pos_lower_bound (d : ℝ → ℝ) (hd : Periodic d 1) (hc : Continuous d)
    (hpos : ∀ x, 0 < d x) : ∃ m > 0, ∀ x, m ≤ d x := by
  obtain ⟨x0, -, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hc.continuousOn
  refine ⟨d x0, hpos x0, fun x => ?_⟩
  have e : d x = d (Int.fract x) := by
    have := hd.sub_int_mul_eq (x := x) ⌊x⌋; simp only [mul_one] at this
    exact this.symm
  rw [e]
  exact hmin ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

lemma exists_semiconj (F : CircleDeg1Lift) (hmono : StrictMono F) (hcont : Continuous F) :
    ∃ φ : CircleDeg1Lift, ∀ x, φ (F x) = φ x + F.translationNumber := by
  set τ := F.translationNumber
  have hFb : Bijective F := ⟨hmono.injective, F.continuous_iff_surjective.1 hcont⟩
  let T : CircleDeg1Lift := ↑(CircleDeg1Lift.translate (Multiplicative.ofAdd τ))
  have hT : ∀ x, T x = τ + x := fun x => CircleDeg1Lift.translate_apply _ _
  have hTb : Bijective T := by
    have : (⇑T) = fun x => τ + x := funext hT
    rw [this]; exact ⟨add_right_injective τ, fun y => ⟨y - τ, by simp⟩⟩
  obtain ⟨φ, hφ⟩ := CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq hFb hTb
    (by rw [CircleDeg1Lift.translationNumber_translate])
  exact ⟨φ, fun x => by rw [hφ x, hT]; ring⟩

/-- Integer iterates `F^n` (`n ≥ 0`) and `G^{-n}` (`n < 0`), `G` an inverse of `F`. -/
def zIter (F G : ℝ → ℝ) (n : ℤ) : ℝ → ℝ := F^[n.toNat] ∘ G^[(-n).toNat]

lemma iterate_cancel {F G : ℝ → ℝ} (hFG : ∀ x, F (G x) = x) (n : ℕ) (x : ℝ) :
    F^[n] (G^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply', hFG, ih]

lemma iterate_zIter {F G : ℝ → ℝ} (hFG : ∀ x, F (G x) = x) (n : ℤ) (M : ℕ)
    (hM : (-n).toNat ≤ M) (x : ℝ) : F^[M] (zIter F G n x) = F^[(M + n).toNat] x := by
  unfold zIter
  rcases le_or_gt 0 n with hn | hn
  · have h1 : (-n).toNat = 0 := by omega
    have h2 : (M + n).toNat = M + n.toNat := by omega
    rw [h1, h2, comp_apply, iterate_zero, id_eq, ← iterate_add_apply]
  · have h1 : n.toNat = 0 := by omega
    obtain ⟨r, hr⟩ : ∃ r, M = r + (-n).toNat := ⟨M - (-n).toNat, by omega⟩
    have h2 : (M + n).toNat = r := by omega
    rw [h1, h2, iterate_zero, comp_apply, id_eq, hr, iterate_add_apply, iterate_cancel hFG]

section Wandering

variable {F : CircleDeg1Lift} {G : ℝ → ℝ} {a b : ℝ}

lemma zIter_disjoint (hFG : ∀ x, F (G x) = x)
    (hWI : ∀ i j : ℕ, i < j → ∀ k : ℤ, ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, F^[i] u ≠ F^[j] v + k)
    {n n' : ℤ} (hnn : n ≠ n') (k : ℤ) {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    zIter F G n u ≠ zIter F G n' v + k := by
  intro h
  set M := (-n).toNat + (-n').toNat
  have e1 := iterate_zIter hFG n M (by omega) u
  have e2 := iterate_zIter hFG n' M (by omega) v
  have h' : F^[M] (zIter F G n u) = F^[M] (zIter F G n' v) + k := by
    rw [h, CircleDeg1Lift.iterate_add_int']
  rw [e1, e2] at h'
  have hne : (M + n).toNat ≠ (M + n').toNat := by omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hWI _ _ hlt k u hu v hv h'
  · refine hWI _ _ hlt (-k) v hv u hu ?_
    rw [h']; push_cast; ring

lemma phi_iterate {φ : ℝ → ℝ} {τ : ℝ} (hφ : ∀ x, φ (F x) = φ x + τ) (n : ℕ) (x : ℝ) :
    φ (F^[n] x) = φ x + n * τ := conj_iterate hφ n x

/-- The semiconjugacy is constant on a wandering interval. -/
lemma phi_const {φ : CircleDeg1Lift} {τ : ℝ} (hτ : Irrational τ) (hφ : ∀ x, φ (F x) = φ x + τ)
    (hWI : ∀ i j : ℕ, i < j → ∀ k : ℤ, ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, F^[i] u ≠ F^[j] v + k)
    {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u ≤ v) : φ u = φ v := by
  rcases (φ.monotone huv).lt_or_eq with hlt | heq
  swap; · exact heq
  exfalso
  set t := min ((φ v - φ u) / 2) (1 / 4)
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t ≤ (φ v - φ u) / 2 := min_le_left _ _
  have ht2 : t ≤ 1 / 4 := min_le_right _ _
  obtain ⟨n, k, hnk⟩ := dense_nat_mul hτ t (half_pos ht0)
  rw [abs_lt] at hnk
  obtain ⟨h1, h2⟩ := hnk
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at h1 h2
    rcases lt_or_ge k 0 with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  set w := F^[n] u + ((-k : ℤ) : ℝ)
  have hw : φ w = φ u + n * τ - k := by
    simp only [w]
    rw [CircleDeg1Lift.map_add_int, phi_iterate hφ]; push_cast; ring
  have hw1 : u < w := by
    by_contra hc; push Not at hc
    have := φ.monotone hc; linarith
  have hw2 : w < v := by
    by_contra hc; push Not at hc
    have := φ.monotone hc; linarith
  refine hWI 0 n (Nat.pos_of_ne_zero hn) (-k) w ⟨hu.1.trans hw1, hw2.trans hv.2⟩ u hu ?_
  simp [w]

end Wandering

/-- **Main estimate.** For a closest return `q`, `|F^q I| · |F^{-q} I| ≥ e^{-W/m} |I|²` for an
interval `I = [a₁, b₁]` on which the semiconjugacy is constant. -/
lemma product_bound (F : CircleDeg1Lift) (hdiff : Differentiable ℝ F) (hmono : StrictMono F)
    {m : ℝ} (hm : 0 < m) (hmF : ∀ x, m ≤ deriv F x)
    (hfin : eVariationOn (deriv F) (Icc 0 2) ≠ ⊤)
    {G : ℝ → ℝ} (hFG : ∀ x, F (G x) = x) (hGmono : StrictMono G)
    {φ : CircleDeg1Lift} {τ : ℝ} (hφ : ∀ x, φ (F x) = φ x + τ)
    (hφG : ∀ (n : ℕ) x, φ (G^[n] x) = φ x - n * τ)
    {q : ℕ} {p : ℤ} (hcr : IsClosestReturn τ q p) (hδ : |q * τ - p| < 1 / 2)
    {a₁ b₁ : ℝ} (hab : a₁ < b₁) (hconst : ∀ x ∈ Icc a₁ b₁, φ x = φ a₁) :
    Real.exp (-((eVariationOn (deriv F) (Icc 0 2)).toReal / m)) * (b₁ - a₁) ^ 2 ≤
      (F^[q] b₁ - F^[q] a₁) * (G^[q] b₁ - G^[q] a₁) := by
  set C := (eVariationOn (deriv F) (Icc 0 2)).toReal / m
  set δ := q * τ - p
  set sφ := φ a₁
  set lo := min a₁ (G^[q] a₁ + p)
  set hi := max b₁ (G^[q] b₁ + p)
  have hGq : StrictMono (G^[q]) := hGmono.iterate q
  have hFq : StrictMono (F^[q]) := hmono.iterate q
  have hlohi : lo < hi := (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _))
  have hφGp : ∀ x ∈ Icc a₁ b₁, φ (G^[q] x + p) = sφ - δ := fun x hx => by
    rw [CircleDeg1Lift.map_add_int, hφG, hconst x hx]; simp only [δ]; ring
  have hφlo : φ lo = min sφ (sφ - δ) := by
    rw [φ.monotone.map_min, hφGp a₁ ⟨le_rfl, hab.le⟩]
  have hφhi : φ hi = max sφ (sφ - δ) := by
    rw [φ.monotone.map_max, hφGp b₁ ⟨hab.le, le_rfl⟩, hconst b₁ ⟨hab.le, le_rfl⟩]
  have hspan : φ hi - φ lo ≤ |δ| := by
    rw [hφlo, hφhi]
    rcases le_total 0 δ with h | h
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg h]; linarith
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonpos h]; linarith
  -- φ on the images of `[lo, hi]`
  have hφimg : ∀ i : ℕ, ∀ y ∈ Icc (F^[i] lo) (F^[i] hi),
      φ lo ≤ φ y - i * τ ∧ φ y - i * τ ≤ φ hi := by
    intro i y hy
    have h1 := φ.monotone hy.1
    have h2 := φ.monotone hy.2
    rw [phi_iterate hφ] at h1 h2
    constructor <;> linarith
  have hlen : ∀ i : ℕ, F^[i] hi - F^[i] lo < 1 := by
    intro i
    by_contra hc; push Not at hc
    have h1 := φ.monotone (show F^[i] lo + ((1 : ℤ) : ℝ) ≤ F^[i] hi by push_cast; linarith)
    rw [CircleDeg1Lift.map_add_int, phi_iterate hφ, phi_iterate hφ] at h1
    push_cast at h1
    have := abs_nonneg δ
    linarith
  have hdisj : ∀ i < q, ∀ j < q, i ≠ j → ∀ k : ℤ, ∀ u ∈ Icc (F^[i] lo) (F^[i] hi),
      ∀ v ∈ Icc (F^[j] lo) (F^[j] hi), u ≠ v + k := by
    intro i hi' j hj hij k u hu v hv huv
    obtain ⟨u1, u2⟩ := hφimg i u hu
    obtain ⟨v1, v2⟩ := hφimg j v hv
    have hφu : φ u = φ v + k := by rw [huv, CircleDeg1Lift.map_add_int]
    -- |(i - j) τ - k| ≤ |δ|
    have hb : |((i : ℝ) - j) * τ - k| ≤ |δ| := by
      rw [abs_le]; constructor <;> nlinarith
    rcases lt_or_gt_of_ne hij with h | h
    · have := hcr.2 (j - i) (by omega) (by omega) (-k)
      have e : |((j - i : ℕ) : ℝ) * τ - ((-k : ℤ) : ℝ)| = |((i : ℝ) - j) * τ - k| := by
        rw [← abs_neg]; congr 1; rw [Nat.cast_sub h.le]; push_cast; ring
      rw [e] at this; linarith
    · have := hcr.2 (i - j) (by omega) (by omega) k
      have e : ((i - j : ℕ) : ℝ) * τ - (k : ℝ) = ((i : ℝ) - j) * τ - k := by
        rw [Nat.cast_sub h.le]
      rw [e] at this; linarith
  -- Denjoy's inequality on any subinterval of `[lo, hi]`
  have hD : ∀ α β, lo ≤ α → α < β → β ≤ hi →
      |Real.log (deriv (F^[q]) α) - Real.log (deriv (F^[q]) β)| ≤ C := by
    intro α β h1 h2 h3
    refine denjoy_ineq hdiff hmono F.map_add_one hm hmF hfin h2 (fun i _ => ?_) ?_
    · have := (hmono.iterate i).monotone h1
      have := (hmono.iterate i).monotone h3
      linarith [hlen i]
    · intro i hi' j hj hij k u hu v hv
      exact hdisj i hi' j hj hij k u ⟨((hmono.iterate i).monotone h1).trans hu.1,
        hu.2.trans ((hmono.iterate i).monotone h3)⟩ v
        ⟨((hmono.iterate j).monotone h1).trans hv.1, hv.2.trans ((hmono.iterate j).monotone h3)⟩
  -- mean value theorem on `[a₁, b₁]` and on `F^{-q}[a₁, b₁]`
  have hDpos : ∀ x, 0 < deriv (F^[q]) x := fun x => by
    rw [deriv_iterate_eq hdiff]
    exact Finset.prod_pos fun i _ => hm.trans_le (hmF _)
  have hcq : Continuous (F^[q]) := hdiff.continuous.iterate q
  have hdq : Differentiable ℝ (F^[q]) := hdiff.iterate q
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (F^[q]) hab hcq.continuousOn hdq.differentiableOn
  obtain ⟨η, hη, hηd⟩ := exists_deriv_eq_slope (F^[q]) (hGq hab) hcq.continuousOn
    hdq.differentiableOn
  rw [iterate_cancel hFG, iterate_cancel hFG] at hηd
  have hperq : ∀ x, F^[q] (x + 1) = F^[q] x + 1 := fun x => by
    have := CircleDeg1Lift.iterate_add_int' F q x 1; push_cast at this; exact this
  have hP : deriv (F^[q]) (η + p) = deriv (F^[q]) η := by
    have := ((deriv_periodic hperq).int_mul p) η
    simpa using this
  set η' := η + (p : ℝ)
  have hξlo : lo < ξ := (min_le_left _ _).trans_lt hξ.1
  have hξhi : ξ < hi := hξ.2.trans_le (le_max_left _ _)
  have hη'lo : lo < η' := (min_le_right _ _).trans_lt (by simp only [η']; linarith [hη.1])
  have hη'hi : η' < hi := (show η' < G^[q] b₁ + p by simp only [η']; linarith [hη.2]).trans_le
    (le_max_right _ _)
  have hcmp : Real.log (deriv (F^[q]) η') - C ≤ Real.log (deriv (F^[q]) ξ) := by
    rcases lt_trichotomy ξ η' with h | h | h
    · have := hD ξ η' hξlo.le h hη'hi.le
      rw [abs_le] at this; linarith [this.1]
    · rw [h]; have : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg hm.le
      linarith
    · have := hD η' ξ hη'lo.le h hξhi.le
      rw [abs_le] at this; linarith [this.2]
  have hexp : Real.exp (-C) * deriv (F^[q]) η' ≤ deriv (F^[q]) ξ := by
    have := Real.exp_le_exp.2 hcmp
    rw [Real.exp_log (hDpos ξ), Real.exp_sub, Real.exp_log (hDpos η')] at this
    rw [Real.exp_neg]
    calc (Real.exp C)⁻¹ * deriv (F^[q]) η' = deriv (F^[q]) η' / Real.exp C := by ring
      _ ≤ _ := this
  rw [hP, hηd] at hexp
  rw [hξd] at hexp
  set ℓ := b₁ - a₁
  set L2 := G^[q] b₁ - G^[q] a₁
  set L1 := F^[q] b₁ - F^[q] a₁
  have hℓ : 0 < ℓ := by simp only [ℓ]; linarith
  have hL2 : 0 < L2 := by simp only [L2]; linarith [hGq hab]
  have key : Real.exp (-C) * ℓ / L2 * ℓ * L2 ≤ L1 / ℓ * ℓ * L2 := by
    have : Real.exp (-C) * (ℓ / L2) ≤ L1 / ℓ := hexp
    have h2 : 0 ≤ ℓ * L2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right this h2
    calc Real.exp (-C) * ℓ / L2 * ℓ * L2 = Real.exp (-C) * (ℓ / L2) * (ℓ * L2) := by ring
      _ ≤ L1 / ℓ * (ℓ * L2) := h3
      _ = L1 / ℓ * ℓ * L2 := by ring
  have e1 : Real.exp (-C) * ℓ / L2 * ℓ * L2 = Real.exp (-C) * ℓ ^ 2 := by
    field_simp
  have e2 : L1 / ℓ * ℓ * L2 = L1 * L2 := by field_simp
  rw [e1, e2] at key
  exact key

lemma exists_finset_closestReturns {τ : ℝ} (hτ : Irrational τ) (N : ℕ) :
    ∃ S : Finset ℕ, S.card = N ∧
      ∀ q ∈ S, ∃ p : ℤ, IsClosestReturn τ q p ∧ |q * τ - p| < 1 / 2 := by
  induction N with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ N ih =>
    obtain ⟨S, hS, hS'⟩ := ih
    obtain ⟨q, p, hcr, hq, hδ⟩ := exists_closestReturn_gt hτ (S.sup id)
    have hqS : q ∉ S := fun h => by
      have := Finset.le_sup (f := id) h
      simp only [id_eq] at this; omega
    refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hqS, hS], fun r hr => ?_⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact ⟨p, hcr, hδ⟩
    · exact hS' r hr

/-- **Denjoy's theorem, analytic core**: no wandering interval. -/
theorem denjoyCore : DenjoyCore := by
  intro F hdiff hpos hcont hbv hirr hWI
  obtain ⟨a, b, hab, hW⟩ := hWI
  set τ := F.translationNumber
  have hmono : StrictMono F := strictMono_of_deriv_pos hpos
  have hFcont : Continuous F := hdiff.continuous
  have hdper := deriv_periodic F.map_add_one
  obtain ⟨m, hm, hmF⟩ := exists_pos_lower_bound (deriv F) hdper hcont hpos
  have hfin := eVariationOn_Icc_zero_two_ne_top _ hdper hcont hbv
  obtain ⟨φ, hφ⟩ := exists_semiconj F hmono hFcont
  have hsurj : Surjective F := F.continuous_iff_surjective.1 hFcont
  set G := surjInv hsurj
  have hFG : ∀ x, F (G x) = x := surjInv_eq hsurj
  have hGF : ∀ x, G (F x) = x := fun x => hmono.injective (hFG _)
  have hGmono : StrictMono G := by
    intro x y hxy
    by_contra h; push Not at h
    have := hmono.monotone h
    rw [hFG, hFG] at this; linarith
  have hGcont : Continuous G :=
    hGmono.monotone.continuous_of_surjective (fun x => ⟨F x, hGF x⟩)
  have hφG : ∀ (n : ℕ) x, φ (G^[n] x) = φ x - n * τ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have := hφ (G (G^[n] x))
      rw [hFG, ih] at this
      rw [iterate_succ_apply']; push_cast; linarith
  set a₁ := a + (b - a) / 3
  set b₁ := b - (b - a) / 3
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hsub : Icc a₁ b₁ ⊆ Ioo a b := fun x hx => ⟨by simp only [a₁] at hx; linarith [hx.1],
    by simp only [b₁] at hx; linarith [hx.2]⟩
  have hconst : ∀ x ∈ Icc a₁ b₁, φ x = φ a₁ := fun x hx =>
    (phi_const hirr hφ hW (hsub ⟨le_rfl, hab₁.le⟩) (hsub hx) hx.1).symm
  set C := (eVariationOn (deriv F) (Icc 0 2)).toReal / m
  set ℓ := b₁ - a₁
  have hℓ : 0 < ℓ := by simp only [ℓ]; linarith
  set c := Real.exp (-C / 2) * ℓ
  have hc : 0 < c := by positivity
  -- each closest return gives an iterate `F^{±q} I` of length `≥ c`
  have hgood : ∀ q : ℕ, ∀ p : ℤ, IsClosestReturn τ q p → |q * τ - p| < 1 / 2 →
      ∃ n : ℤ, n.natAbs = q ∧ c ≤ zIter F G n b₁ - zIter F G n a₁ := by
    intro q p hcr hδ
    have hpb := product_bound F hdiff hmono hm hmF hfin hFG hGmono hφ hφG hcr hδ hab₁ hconst
    have hL1 : 0 < F^[q] b₁ - F^[q] a₁ := by linarith [(hmono.iterate q) hab₁]
    have hL2 : 0 < G^[q] b₁ - G^[q] a₁ := by linarith [(hGmono.iterate q) hab₁]
    have hcc : c * c = Real.exp (-C) * ℓ ^ 2 := by
      simp only [c]
      rw [show Real.exp (-C / 2) * ℓ * (Real.exp (-C / 2) * ℓ) =
        (Real.exp (-C / 2) * Real.exp (-C / 2)) * ℓ ^ 2 by ring, ← Real.exp_add]
      ring_nf
    by_cases h1 : c ≤ F^[q] b₁ - F^[q] a₁
    · refine ⟨q, by simp, ?_⟩
      simpa [zIter] using h1
    · refine ⟨-(q : ℤ), by simp, ?_⟩
      have h2 : c ≤ G^[q] b₁ - G^[q] a₁ := by
        by_contra h2
        push Not at h1 h2
        have := mul_lt_mul'' h1 h2 hL1.le hL2.le
        linarith
      simpa [zIter] using h2
  -- pigeonhole
  obtain ⟨S, hS, hS'⟩ := exists_finset_closestReturns hirr (⌊1 / c⌋₊ + 2)
  classical
  let nf : ℕ → ℤ := fun q =>
    if h : ∃ n : ℤ, n.natAbs = q ∧ c ≤ zIter F G n b₁ - zIter F G n a₁ then h.choose else 0
  have hnf : ∀ q ∈ S, (nf q).natAbs = q ∧ c ≤ zIter F G (nf q) b₁ - zIter F G (nf q) a₁ := by
    intro q hq
    obtain ⟨p, hcr, hδ⟩ := hS' q hq
    have h := hgood q p hcr hδ
    rw [show nf q = h.choose from dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  have hinj : Set.InjOn nf S := fun q hq r hr hqr => by
    rw [← (hnf q hq).1, ← (hnf r hr).1, hqr]
  set T := S.image nf
  have hT : T.card = ⌊1 / c⌋₊ + 2 := by rw [Finset.card_image_of_injOn hinj, hS]
  have hEcont : ∀ n : ℤ, Continuous (zIter F G n) := fun n =>
    (hFcont.iterate _).comp (hGcont.iterate _)
  have hEsurj : ∀ n : ℤ, ∀ u ∈ Ioo (zIter F G n a₁) (zIter F G n b₁),
      ∃ t ∈ Ioo a₁ b₁, zIter F G n t = u := fun n u hu =>
    intermediate_value_Ioo hab₁.le (hEcont n).continuousOn hu
  have hcard := card_le_of_disjoint_mod_one T (fun n => zIter F G n a₁) (fun n => zIter F G n b₁)
    hc (fun n hn => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
      exact (hnf q hq).2)
    (fun n _ n' _ hnn k u hu v hv => by
      obtain ⟨t, ht, rfl⟩ := hEsurj n u hu
      obtain ⟨t', ht', rfl⟩ := hEsurj n' v hv
      exact zIter_disjoint hFG hW hnn k (hsub (Ioo_subset_Icc_self ht))
        (hsub (Ioo_subset_Icc_self ht')))
  omega

end TuriMath.DenjoyRotationNumber
