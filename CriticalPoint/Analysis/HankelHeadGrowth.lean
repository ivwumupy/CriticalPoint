module

public import CriticalPoint.Analysis.AngularColumnSquareBounds
public import CriticalPoint.Analysis.HankelCoefficientPairing
public import CriticalPoint.Analysis.PolarEnergyParseval
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic

/-! The exterior integral (7.7) and the coefficient bound of Proposition 7.7. -/

public section

open MeasureTheory Set Real Filter
open scoped Topology ENNReal

namespace CriticalPoint

/-- A decaying annular norm estimate sums geometrically on the exterior of a disk. -/
theorem radial_exterior_of_annuli (f : ℝ → ℂ) {A p R : ℝ}
    (hR : 0 < R) (hp : p < 0)
    (hi : ∀ t, R ≤ t → IntegrableOn f (Ioc t (2*t)) hankelMeasure)
    (hb : ∀ t, R ≤ t → (∫ r in Ioc t (2*t), ‖f r‖ ∂hankelMeasure) ≤ A * t^p) :
    IntegrableOn f (Ioi R) hankelMeasure ∧
    (∫ r in Ioi R, ‖f r‖ ∂hankelMeasure) ≤ A * R^p * (1 - (2:ℝ)^p)⁻¹ := by
  let t (n : ℕ) := (2:ℝ)^n * R
  let S (n : ℕ) := Ioc (t n) (t (n+1))
  have ht₀ : t 0 = R := by simp [t]
  have hm : Monotone t := fun a b h ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) hR.le
  have hge (n : ℕ) : R ≤ t n := ht₀ ▸ hm (Nat.zero_le n)
  have hS (n : ℕ) : S n = Ioc (t n) (2*t n) := by simp [S,t,pow_succ]; ring_nf
  have hu : ⋃ n, S n = Ioi R := by
    rw [← ht₀]
    apply iUnion_Ioc_map_succ_eq_Ioi (fun i ↦ hm (Nat.zero_le i))
    have ht : Tendsto t atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hR
    apply not_bddAbove_iff.mpr
    intro b
    obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop b).exists
    exact ⟨t n, mem_range_self n, hn⟩
  have hI (n) : IntegrableOn f (S n) hankelMeasure := hS n ▸ hi _ (hge n)
  have hq : (2:ℝ)^p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hp
  have hsum := (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) hq).mul_left (A * R^p)
  let b (n : ℕ) := ∫ r in S n, ‖f r‖ ∂hankelMeasure
  have hle (n : ℕ) : b n ≤ (A * R^p) * ((2:ℝ)^p)^n := by
    dsimp only [b]
    rw [hS]
    apply (hb _ (hge n)).trans_eq
    dsimp only [t]
    rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n:ℝ) p, Real.rpow_mul_natCast (by norm_num)]
    ring
  have hs : Summable b := Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle hsum.summable
  have hInt := integrableOn_iUnion_of_summable_integral_norm hI hs
  rw [← hu]
  refine ⟨hInt, ?_⟩
  rw [integral_iUnion (s := S) (fun _ ↦ measurableSet_Ioc) hm.pairwise_disjoint_on_Ioc_succ hInt.norm]
  exact (hs.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq

/-- Convert the radial measure to Lebesgue measure on a positive interval. -/
theorem integral_hankelMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ r in Ioc a b, f r ∂hankelMeasure) = ∫ r in Ioc a b, r * f r := by
  rw [hankelMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    ENNReal.measurable_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
    measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc a b ⊆ Ioi 0 from fun _ h ↦ ha.trans_lt h.1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [ENNReal.toReal_ofReal (ha.trans hr.1.le), smul_eq_mul]

/-- The squared kernel mass on one annulus, from the pointwise bound in Lemma A.8. -/
theorem radial_kernel_annulus_sq (Z : ℝ → ℂ) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hZ : ∀ r, t ≤ r → ‖Z r‖ ≤ K * r ^ (-(3/2):ℝ)) :
    (∫ r in Ioc t (2*t), ‖Z r‖^2 ∂hankelMeasure) ≤ 2*K^2*t⁻¹ := by
  rw [integral_hankelMeasure_Ioc ht.le]
  let B := K * t ^ (-(3/2):ℝ)
  have hb (r : ℝ) (hr : r ∈ Ioc t (2*t)) : r * ‖Z r‖^2 ≤ (2*t)*B^2 := by
    apply mul_le_mul hr.2 _ (sq_nonneg _) (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (hZ _ hr.1.le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht hr.1.le (by norm_num)) hK)
  calc
    _ ≤ ∫ _ in Ioc t (2*t), (2*t)*B^2 := by
      apply integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a:=t) (b:=2*t))] with r hr
        exact mul_nonneg (ht.trans hr.1).le (sq_nonneg _)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · exact (ae_restrict_mem measurableSet_Ioc).mono hb
    _ = 2*K^2*t⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      dsimp only [B]
      rw [mul_pow, ← Real.rpow_mul_natCast ht.le]
      norm_num
      field_simp
      ring

/-- The exterior norm of the bilinear pairing in (7.7), using the disk
square-energy estimate at exponent one half and the pointwise kernel estimate. -/
theorem radial_pairing_exterior (D Z : ℝ → ℂ) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hD : ∀ t, 1 ≤ t → MemLp D 2 (hankelMeasure.restrict (Ioc 0 (2*t))))
    (hZ : MemLp Z 2 hankelMeasure)
    (hk : ∀ r, 1 ≤ r → ‖Z r‖ ≤ K * r ^ (-(3/2):ℝ))
    (hb : ∀ t, 1 ≤ t → (∫ r in Ioc 0 (2*t), ‖D r‖^2 ∂hankelMeasure) ≤ B*t^((1/2):ℝ))
    {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn (fun r ↦ D r * Z r) (Ioi R) hankelMeasure ∧
    (∫ r in Ioi R, ‖D r * Z r‖ ∂hankelMeasure) ≤
      (B+1)*2*K*R^(-(1/4):ℝ)*(1-(2:ℝ)^(-(1/4):ℝ))⁻¹ := by
  have hD' (t : ℝ) (ht : R ≤ t) : MemLp D 2 (hankelMeasure.restrict (Ioc t (2*t))) :=
    (hD _ (hR.trans ht)).mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_left (by linarith : 0 ≤ t)) le_rfl)
  apply radial_exterior_of_annuli _ (by linarith) (by norm_num)
    (fun t ht ↦ (hD' _ ht).integrable_mul (hZ.restrict _))
  intro t ht
  have ht₀ : 0 < t := by linarith
  have ha₀ := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := D) (g := Z) (by simpa using hD' t ht) (by simpa using hZ.restrict (Ioc t (2*t)))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at ha₀
  have ha := pow_le_pow_left₀ (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ha₀ 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at ha
  have hDb := setIntegral_mono_set ((hD _ (hR.trans ht)).integrable_norm_pow (by norm_num))
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall
      (Ioc_subset_Ioc_left (by linarith : 0 ≤ t) : Ioc t (2*t) ⊆ Ioc 0 (2*t)))
  have hk' := radial_kernel_annulus_sq Z hK ht₀ (fun r hr ↦ hk _ (hR.trans (ht.trans hr)))
  have hsq := ha.trans (mul_le_mul (hDb.trans (hb _ (hR.trans ht))) hk'
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  change (∫ r in Ioc t (2*t), ‖D r * Z r‖ ∂hankelMeasure) ≤ _
  simp only [norm_mul]
  apply (sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by positivity : 0 ≤ (B+1)*2*K*t^(-(1/4):ℝ))).mp
  apply hsq.trans
  rw [mul_pow, ← Real.rpow_mul_natCast ht₀.le, show -(1/4:ℝ)*(2:ℕ) = -(1/2:ℝ) by norm_num]
  have he : t^((1/2):ℝ) * t⁻¹ = t^(-(1/2):ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht₀]
    norm_num
  calc
    _ = 2*B*K^2*(t^((1/2):ℝ)*t⁻¹) := by ring
    _ ≤ _ := by
      rw [he]
      gcongr
      nlinarith [mul_nonneg (sq_nonneg (B+1)) (sq_nonneg K),
        mul_nonneg (sq_nonneg B) (sq_nonneg K), mul_nonneg hB (sq_nonneg K), sq_nonneg K]

private theorem mode_count_le {M : ℝ} (hM : 1 ≤ M) (T : Finset ℤ)
    (hT : ∀ m ∈ T, |(m:ℝ)| ≤ M) : (T.card : ℝ) ≤ 3*M := by
  have hs : T ⊆ Finset.Icc (-⌊M⌋) ⌊M⌋ := by
    intro m hm
    have h := abs_le.mp (hT m hm)
    have hn : (-m : ℤ) ≤ ⌊M⌋ := Int.le_floor.mpr (by push_cast; linarith [h.1])
    exact Finset.mem_Icc.mpr ⟨by omega, Int.le_floor.mpr h.2⟩
  have hf : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr (by linarith)
  have hc : (T.card : ℤ) ≤ _ := Int.ofNat_le.mpr (Finset.card_le_card hs)
  rw [Int.card_Icc_of_le (a := -⌊M⌋) (b := ⌊M⌋) (by omega)] at hc
  have hc' : (T.card : ℝ) ≤ (⌊M⌋ : ℝ) + 1 - -(⌊M⌋ : ℝ) := by exact_mod_cast hc
  linarith [Int.floor_le M]

/-- Proposition 7.7 for recovered columns with the disk bounds of Proposition 7.5,
the uniform kernel mass from A.7, and the outer kernel bound from A.8. -/
theorem coefficient_sq_head_of_hankel_bounds (c : ℤ → ℂ) {n : ℕ}
    (j : Fin n → ℤ) (η : Fin n → ℂ)
    (hrec : ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m)
    (D Z : Fin n → ℤ → ℝ → ℂ)
    (hrep : ∀ i m, angularProductColumn c (j i) m =
      2 * ∫ r, D i m r * Z i m r ∂hankelMeasure)
    (hD : ∀ i m R, 1 ≤ R → MemLp (D i m) 2 (hankelMeasure.restrict (Ioc 0 R)))
    (hZ : ∀ i m, MemLp (Z i m) 2 hankelMeasure)
    (hk : ∀ i, ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧
      (∀ m R, 1 ≤ R → (∫ r in Ioc 0 R, ‖Z i m r‖^2 ∂hankelMeasure) ≤ A) ∧
      ∀ m r, 1 ≤ r → ‖Z i m r‖ ≤ K * (1 + |(m:ℝ)|)^2 * r^(-(3/2):ℝ))
    (he : ∀ δ : ℝ, 0 < δ → ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ T : Finset ℤ,
      (∫ r in Ioc 0 R, ∑ m ∈ T, ‖D i m r‖^2 ∂hankelMeasure) ≤ B * R^δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, |(m:ℝ)| ≤ M) →
      ∑ m ∈ T, ‖c m‖^2 ≤ C * M^ε := by
  let P (M : ℝ) (T : Finset ℤ) := 1 ≤ M ∧ ∀ m ∈ T, |(m:ℝ)| ≤ M
  suffices hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ M T, P M T → ∑ m ∈ T, ‖c m‖^2 ≤ C*M^ε by
    obtain ⟨C,hC,h⟩ := hc
    exact ⟨C,hC,fun M hm T hT ↦ h M T ⟨hm,hT⟩⟩
  apply coefficient_sq_bound_of_columns c j η hrec P (fun M ↦ M^ε)
  intro i
  obtain ⟨A,K,hA,hK,hin,hout⟩ := hk i
  obtain ⟨B,hB,hsmall⟩ := he (ε/10) (by positivity) i
  obtain ⟨B',hB',hlarge⟩ := he (1/2) (by norm_num) i
  let L := B'*(2:ℝ)^((1/2):ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb (m : ℤ) (t : ℝ) (ht : 1 ≤ t) :
      (∫ r in Ioc 0 (2*t), ‖D i m r‖^2 ∂hankelMeasure) ≤ L*t^((1/2):ℝ) := by
    have h := hlarge (2*t) (by linarith) {m}
    simpa [L,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ t),mul_assoc] using h
  let G := (L+1)*2*K*(1-(2:ℝ)^(-(1/4):ℝ))⁻¹
  have hq : (2:ℝ)^(-(1/4):ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let H := angularProductColumn c (j i)
  have hsplit (M R : ℝ) (hM : 1 ≤ M) (hR : 1 ≤ R) (T : Finset ℤ) (hT : ∀ m ∈ T, |(m:ℝ)| ≤ M) :
      ∑ m ∈ T, ‖H m‖^2 ≤ (8*A*B)*R^(ε/10) + (8*48*G^2)*M^5*R^(-(1/2):ℝ) := by
    let f (m : ℤ) (r : ℝ) := D i m r * Z i m r
    let u (m : ℤ) := ∫ r in Ioc 0 R, f m r ∂hankelMeasure
    let v (m : ℤ) := ∫ r in Ioi R, f m r ∂hankelMeasure
    have hex (m : ℤ) := radial_pairing_exterior (D i m) (Z i m)
      (K := K*(1+|(m:ℝ)|)^2) (by positivity) hL
      (fun t ht ↦ hD i m (2*t) (by linarith)) (hZ i m) (hout m) (hb m) hR
    have hm (m : ℤ) : ‖H m‖^2 ≤ 8*(‖u m‖^2+‖v m‖^2) := by
      have hrestrict : hankelMeasure.restrict (Ioi 0) = hankelMeasure := by
        simp [hankelMeasure, restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hsum : (∫ r, f m r ∂hankelMeasure) = u m + v m := by
        calc
          _ = ∫ r in Ioi 0, f m r ∂hankelMeasure := by rw [hrestrict]
          _ = _ := by
            rw [← Ioc_union_Ioi_eq_Ioi (by linarith : 0 ≤ R)]
            exact setIntegral_union (f := f m) (s := Ioc 0 R) (t := Ioi R)
              (Set.disjoint_left.mpr fun x hx hy ↦ (not_lt_of_ge hx.2) hy) measurableSet_Ioi
              ((hD i m R hR).integrable_mul ((hZ i m).restrict _)) (hex m).1
      change ‖angularProductColumn c (j i) m‖^2 ≤ _
      rw [hrep, show (∫ r, D i m r * Z i m r ∂hankelMeasure) = u m + v m from hsum, norm_mul]
      norm_num only [Complex.norm_two]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u m) (v m)) 2
      nlinarith [sq_nonneg (‖u m‖ - ‖v m‖)]
    have hv (m : ℤ) (hm : m ∈ T) : ‖v m‖^2 ≤
        16*G^2*M^4*R^(-(1/2):ℝ) := by
      have hnorm := (norm_integral_le_integral_norm (μ := hankelMeasure.restrict (Ioi R)) (f m)).trans (hex m).2
      have hnorm' : ‖v m‖ ≤ G*(2*M)^2*R^(-(1/4):ℝ) := by
        apply hnorm.trans
        calc
          _ = G*(1+|(m:ℝ)|)^2*R^(-(1/4):ℝ) := by dsimp [G]; ring
          _ ≤ _ := by gcongr; linarith [hT m hm]
      apply (pow_le_pow_left₀ (norm_nonneg _) hnorm' 2).trans_eq
      rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ R), show -(1/4:ℝ)*(2:ℕ) = -(1/2:ℝ) by norm_num]
      ring
    have hu := sum_sq_radial_pairings_le T (D i) (Z i) (Ioc 0 R)
      (fun m _ ↦ hD i m R hR) (fun m _ ↦ (hZ i m).restrict _) (fun m _ ↦ hin m R hR)
      hA (hsmall R hR T)
    have hvsum := Finset.sum_le_sum hv
    simp only [Finset.sum_const, nsmul_eq_mul] at hvsum
    calc
      _ ≤ ∑ m ∈ T, 8*(‖u m‖^2+‖v m‖^2) := Finset.sum_le_sum fun m _ ↦ hm m
      _ = 8*((∑ m ∈ T, ‖u m‖^2)+(∑ m ∈ T, ‖v m‖^2)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8*(A*(B*R^(ε/10)) + (3*M)*(16*G^2*M^4*R^(-(1/2):ℝ))) := by
        gcongr
        exact hvsum.trans (mul_le_mul_of_nonneg_right (mode_count_le hM T hT) (by positivity))
      _ = _ := by ring
  obtain h := column_sq_growth_at_radial_split H ε _ _ hε.le (by positivity) hsplit
  exact ⟨_,by positivity,fun M T hm ↦ h M hm.1 T hm.2⟩

end CriticalPoint
