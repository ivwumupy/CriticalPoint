module

public import CriticalPoint.Analysis.CanonicalWeakDivergence
public import CriticalPoint.Analysis.CanonicalWeakDivergenceLimit
public import CriticalPoint.Analysis.WeakScalarTensorProduct
import CriticalPoint.Analysis.WeakLpProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-!
# Complementary product limits on a canonical patch

On a relatively compact open subset of a genuine canonical chart, let `V` have
an L3/2 weak gradient `G`, and let the bounded measurable endomorphism field `P`
have an L3/2 weak operator derivative `K`. Strong L3 convergence of `Vseq` and
`Pseq`, bounded weak-star convergence of `Wseq` to `c P` for nonzero `c`, and
a uniform L3/2 bound on `Dseq` pass the two canonical weak divergence systems
to the identity `div(V P) = V div(P) - 2 P(div(P))` almost everywhere.

First, `canonical_divergence_tendsto_of_weakStar` derives localized weak L3/2
convergence of `Dseq` to `c div(P)` from the first test system and its uniform
bound. Its compact cutoff argument applies whole-plane test density only to
localized Lp functions. Scalar functional Holder pairings then pass both
strong/weak products, while the uniform tensor bound controls the moving
scalar in the weak-star product. Expanding the actual metric-density and
Levi-Civita coefficients passes the second canonical test system to the limit
and cancels `c`. The genuine weak scalar/tensor product rule constructs the jet
`J = (toDual G).smulRight P + V K`; the canonical weak divergence identification
then yields the asserted pointwise identity.

The metric density, inverse metric and Levi-Civita corrections are the actual
ones of the given smooth metric. Endomorphisms retain their operator norm and
are tested by continuous linear scalar functionals. The theorem supplies the
analytic product passage for transverse alignment, without assuming projection
membership, a first balance, or divergence convergence.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.5, p. 15, the distributional
product calculation following (4.5)--(4.6).
-/

@[expose] public section

set_option synthInstance.maxHeartbeats 100000
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Bundle Filter MeasureTheory Set ContinuousLinearMap
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance canonicalComplementaryProductEndNorm : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalComplementaryProductEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance canonicalComplementaryProductJetNorm : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance canonicalComplementaryProductJetSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance canonicalComplementaryProductThree : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance canonicalComplementaryProductThreeHalves : Fact ((1 : ℝ≥0∞) ≤ 3/2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩
local instance canonicalComplementaryProductConjugate : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3/2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

private theorem pairing_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fseq wseq : ℕ → α → ℝ} {f w : α → ℝ}
    (hfseq : ∀ n, MemLp (fseq n) 3 μ) (hf : MemLp f 3 μ)
    (hwseq : ∀ n, MemLp (wseq n) (3/2) μ) (_hw : MemLp w (3/2) μ)
    (hstrong : Tendsto (fun n ↦ eLpNorm (fseq n - f) 3 μ) atTop (𝓝 0))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hbound : ∀ n, eLpNorm (wseq n) (3/2) μ ≤ A)
    (hfixed : Tendsto (fun n ↦ ∫ x, f x * wseq n x ∂μ) atTop
      (𝓝 (∫ x, f x * w x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, fseq n x * wseq n x ∂μ) atTop
      (𝓝 (∫ x, f x * w x ∂μ)) := by
  let L : Lp ℝ 3 μ →L[ℝ] Lp ℝ (3/2) μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 3 (3/2)
  let F n := (hfseq n).toLp (fseq n)
  let F₀ := hf.toLp f
  let W n := (hwseq n).toLp (wseq n)
  have hFt : Tendsto F atTop (𝓝 F₀) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr hstrong
  have hWb n : ‖W n‖ ≤ A.toReal := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hA (hbound n)
  have hpair n : L (F n - F₀) (W n) =
      (∫ x, fseq n x * wseq n x ∂μ) - (∫ x, f x * wseq n x ∂μ) := by
    rw [map_sub, sub_apply]
    simp only [L, ContinuousLinearMap.lpPairing_eq_integral,
      ContinuousLinearMap.mul_apply']
    congr 1 <;> apply integral_congr_ae
    · filter_upwards [(hfseq n).coeFn_toLp, (hwseq n).coeFn_toLp] with x hx hy
      simp only [F, W] at *
      rw [hx, hy]
    · filter_upwards [hf.coeFn_toLp, (hwseq n).coeFn_toLp] with x hx hy
      simp only [F₀, W] at *
      rw [hx, hy]
  have herror : Tendsto (fun n ↦ L (F n - F₀) (W n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ (L.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_left (hWb n) (mul_nonneg (norm_nonneg L) (norm_nonneg (F n - F₀)))))
    simpa using (((hFt.sub_const F₀).norm.const_mul ‖L‖).mul_const A.toReal)
  have := herror.add hfixed
  simpa only [hpair, sub_add_cancel, zero_add] using this

private theorem strong_scalar_coefficient {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {Fseq : ℕ → α → E} {F : α → E}
    (hFseq : ∀ n, MemLp (Fseq n) 3 μ) (hF : MemLp F 3 μ)
    (hconv : Tendsto (fun n ↦ eLpNorm (Fseq n - F) 3 μ) atTop (𝓝 0))
    (ell : E →L[ℝ] ℝ) {a : α → ℝ} (ha : MemLp a ⊤ μ) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ a x * ell (Fseq n x)) -
      (fun x ↦ a x * ell (F x))) 3 μ) atTop (𝓝 0) := by
  let A := lpNorm a ⊤ μ
  have hAb : ∀ᵐ x ∂μ, ‖a x‖ ≤ A := ae_le_lpNorm_exponent_top ha
  have hmaj : Tendsto (fun n ↦ ENNReal.ofReal (A * ‖ell‖) *
      eLpNorm (Fseq n - F) 3 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj (fun _ ↦ bot_le)
  intro n
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((ha.aestronglyMeasurable.mul (ell.continuous.comp_aestronglyMeasurable
      (hFseq n).aestronglyMeasurable)).sub
        (ha.aestronglyMeasurable.mul (ell.continuous.comp_aestronglyMeasurable
          hF.aestronglyMeasurable)))
  filter_upwards [hAb] with x hx
  change ‖a x * ell (Fseq n x) - a x * ell (F x)‖ ≤ _
  rw [← mul_sub, ← map_sub, norm_mul]
  calc
    _ ≤ A * (‖ell‖ * ‖Fseq n x - F x‖) :=
      mul_le_mul hx (ell.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = _ := (mul_assoc _ _ _).symm


private theorem weakstar_product_limit {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    {Vseq : ℕ → α → ℝ} {V : α → ℝ} {Wseq : ℕ → α → E} {P : α → E}
    {B c : ℝ} (_hB : 0 ≤ B)
    (hVseq : ∀ n, MemLp (Vseq n) 3 μ) (hV : MemLp V 3 μ)
    (hstrong : Tendsto (fun n ↦ eLpNorm (Vseq n - V) 3 μ) atTop (𝓝 0))
    (hW : ∀ n, AEStronglyMeasurable (Wseq n) μ) (hP : AEStronglyMeasurable P μ)
    (hWb : ∀ n, ∀ᵐ x ∂μ, ‖Wseq n x‖ ≤ B) (hPb : ∀ᵐ x ∂μ, ‖P x‖ ≤ B)
    (hweak : ∀ (ell : E →L[ℝ] ℝ) (φ : α → ℝ), Integrable φ μ →
      Tendsto (fun n ↦ ∫ x, ell (Wseq n x) * φ x ∂μ) atTop
        (𝓝 (c * ∫ x, ell (P x) * φ x ∂μ)))
    (ell : E →L[ℝ] ℝ) {a : α → ℝ} (ha : MemLp a ⊤ μ) :
    Tendsto (fun n ↦ ∫ x, Vseq n x * a x * ell (Wseq n x) ∂μ) atTop
      (𝓝 (c * ∫ x, V x * a x * ell (P x) ∂μ)) := by
  have hPtop : MemLp P ⊤ μ := memLp_top_of_bound hP B hPb
  have hWtop n : MemLp (Wseq n) ⊤ μ := memLp_top_of_bound (hW n) B (hWb n)
  have ha32 : MemLp a (3/2) μ := ha.mono_exponent le_top
  have hwseq n : MemLp (fun x ↦ a x * ell (Wseq n x)) (3/2) μ :=
    ha32.mul (ell.comp_memLp' (hWtop n))
  have hw : MemLp (fun x ↦ c * (a x * ell (P x))) (3/2) μ :=
    (ha32.mul (ell.comp_memLp' hPtop)).const_mul c
  have hbound n : eLpNorm (fun x ↦ a x * ell (Wseq n x)) (3/2) μ ≤
      ENNReal.ofReal (‖ell‖ * B) * eLpNorm a (3/2) μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hwseq n).aestronglyMeasurable
    filter_upwards [hWb n] with x hx
    rw [norm_mul, mul_comm (‖a x‖)]
    exact mul_le_mul_of_nonneg_right ((ell.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)
  have hfixed : Tendsto (fun n ↦ ∫ x, V x * (a x * ell (Wseq n x)) ∂μ) atTop
      (𝓝 (∫ x, V x * (c * (a x * ell (P x))) ∂μ)) := by
    have h := hweak ell (fun x ↦ V x * a x)
      ((hV.integrable (by norm_num)).mul_of_top_left ha)
    convert h using 1
    · funext n
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
    · congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
  have h := pairing_limit hVseq hV hwseq hw hstrong
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha32.eLpNorm_ne_top) hbound hfixed
  convert h using 1
  · funext n
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by ring
  · congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by ring

private theorem strong_weak_product_limit {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {Fseq : ℕ → α → E} {F : α → E} {Dseq : ℕ → α → Plane} {D : α → Plane}
    {B c : ℝ}
    (hFseq : ∀ n, MemLp (Fseq n) 3 μ) (hF : MemLp F 3 μ)
    (hstrong : Tendsto (fun n ↦ eLpNorm (Fseq n - F) 3 μ) atTop (𝓝 0))
    (hDseq : ∀ n, MemLp (Dseq n) (3/2) μ) (hD : MemLp D (3/2) μ)
    (hDb : ∀ n, eLpNorm (Dseq n) (3/2) μ ≤ ENNReal.ofReal B)
    {χ : α → ℝ} (hχ : MemLp χ ⊤ μ)
    (hweak : ∀ (ell : Plane →L[ℝ] ℝ) (φ : α → ℝ), MemLp φ 3 μ →
      Tendsto (fun n ↦ ∫ x, χ x * ell (Dseq n x) * φ x ∂μ) atTop
        (𝓝 (c * ∫ x, χ x * ell (D x) * φ x ∂μ)))
    (ell : E →L[ℝ] ℝ) (ellD : Plane →L[ℝ] ℝ) {a : α → ℝ} (ha : MemLp a ⊤ μ) :
    Tendsto (fun n ↦ ∫ x, a x * ell (Fseq n x) * (χ x * ellD (Dseq n x)) ∂μ) atTop
      (𝓝 (c * ∫ x, a x * ell (F x) * (χ x * ellD (D x)) ∂μ)) := by
  let fseq n x := a x * ell (Fseq n x)
  let f x := a x * ell (F x)
  have hfseq n : MemLp (fseq n) 3 μ := ha.mul (ell.comp_memLp' (hFseq n))
  have hf : MemLp f 3 μ := ha.mul (ell.comp_memLp' hF)
  have hfs : Tendsto (fun n ↦ eLpNorm (fseq n - f) 3 μ) atTop (𝓝 0) :=
    strong_scalar_coefficient hFseq hF hstrong ell ha
  have hwseq n : MemLp (fun x ↦ χ x * ellD (Dseq n x)) (3/2) μ :=
    hχ.mul (ellD.comp_memLp' (hDseq n))
  have hw : MemLp (fun x ↦ c * (χ x * ellD (D x))) (3/2) μ :=
    (hχ.mul (ellD.comp_memLp' hD)).const_mul c
  let A := lpNorm χ ⊤ μ * ‖ellD‖
  have hbound n : eLpNorm (fun x ↦ χ x * ellD (Dseq n x)) (3/2) μ ≤
      ENNReal.ofReal A * ENNReal.ofReal B := by
    apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hwseq n).aestronglyMeasurable
      (c := A) (g := Dseq n) ?_ (3/2)).trans
      (mul_le_mul_right (hDb n) _)
    filter_upwards [ae_le_lpNorm_exponent_top hχ] with x hx
    rw [norm_mul]
    calc
      _ ≤ lpNorm χ ⊤ μ * (‖ellD‖ * ‖Dseq n x‖) :=
        mul_le_mul hx (ellD.le_opNorm _) (norm_nonneg _) ((norm_nonneg _).trans hx)
      _ = _ := (mul_assoc _ _ _).symm
  have hfixed : Tendsto (fun n ↦ ∫ x, f x * (χ x * ellD (Dseq n x)) ∂μ) atTop
      (𝓝 (∫ x, f x * (c * (χ x * ellD (D x))) ∂μ)) := by
    have h := hweak ellD f hf
    convert h using 1
    · funext n
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
    · congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by ring
  have h := pairing_limit hfseq hf hwseq hw hfs
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hbound hfixed
  convert h using 1
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by dsimp only [f]; ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem christoffel_continuousOn (g : SmoothMetric M) (p : M) (k i j : Fin 2) :
    ContinuousOn (fun z ↦ coordinateChristoffel g p z k i j)
      (extChartAt model p).target := by
  have hG (a b : Fin 2) := (metricComponent_contDiffOn g p a b).continuousOn
  have hdet : ContinuousOn
      (fun z ↦ Matrix.det (fun a b : Fin 2 ↦ metricComponent g p a b z))
      (extChartAt model p).target := by
    change ContinuousOn (fun z ↦ (Matrix.of (fun a b : Fin 2 ↦
      metricComponent g p a b z)).det) (extChartAt model p).target
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hinv (a b : Fin 2) : ContinuousOn (fun z ↦ coordinateMetricInverse g p z a b)
      (extChartAt model p).target := by
    have hdi := hdet.inv₀ (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
    fin_cases a <;> fin_cases b
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def] using hdi.mul (hG 1 1)
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def, Pi.neg_def] using hdi.mul (hG 0 1).neg
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def, Pi.neg_def] using hdi.mul (hG 1 0).neg
    · simpa [coordinateMetricInverse, Pi.mul_def, Pi.inv_def] using hdi.mul (hG 0 0)
  have hpartial (a b c : Fin 2) : ContinuousOn
      (fun z ↦ coordinatePartial (metricComponent g p a b) z c)
      (extChartAt model p).target :=
    ((metricComponent_contDiffOn g p a b).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target (I := model) p) (by simp)).clm_apply continuousOn_const
  exact continuousOn_const.mul (continuousOn_finsetSum _ (fun l _ ↦
    (hinv k l).mul (((hpartial j l i).add (hpartial i l j)).sub (hpartial i j l))))


private theorem coefficient_memLp_top {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane))) {f : Plane → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set Plane))) :
    MemLp f ⊤ (volume.restrict (Ω : Set Plane)) := by
  obtain ⟨A, hA⟩ := hΩ.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) A
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  exact hA z (subset_closure hz)

private def entry (i j : Fin 2) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single j 1))

private theorem apply_component (A : Plane →L[ℝ] Plane) (v : Plane) (i : Fin 2) :
    (A v) i = ∑ j : Fin 2, entry i j A * v j := by
  have hv := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
  conv_lhs => rw [← hv, map_sum]
  simp only [Fin.sum_univ_two, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    EuclideanSpace.coe_proj]
  ring

private theorem connection_column (g : SmoothMetric M) (p : M) (z : Plane) (i j l : Fin 2) :
    (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
      (EuclideanSpace.single l 1)) j = coordinateChristoffel g p z j i l := by
  rw [endomorphismConnectionCoordinate_apply]
  fin_cases i <;> fin_cases l <;> fin_cases j <;> simp [PiLp.smul_apply]

private theorem tests_limit (g : SmoothMetric M) (p : M) {Ω : TopologicalSpace.Opens Plane}
    (hΩ : IsCompact (closure (Ω : Set Plane)))
    (hΩt : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    {Useq : ℕ → Plane → Plane →L[ℝ] Plane} {U : Plane → Plane →L[ℝ] Plane}
    {Rseq : ℕ → Plane → Plane} {R : Plane → Plane} {c : ℝ} (hc : c ≠ 0)
    (hUseq : ∀ n, Integrable (Useq n) (volume.restrict (Ω : Set Plane)))
    (hU : Integrable U (volume.restrict (Ω : Set Plane)))
    (hRseq : ∀ n, Integrable (Rseq n) (volume.restrict (Ω : Set Plane)))
    (hR : Integrable R (volume.restrict (Ω : Set Plane)))
    (htest : ∀ n, CanonicalWeakDivergenceTests g p Ω (Useq n) (Rseq n))
    (hUlim : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane → ℝ),
      MemLp a ⊤ (volume.restrict (Ω : Set Plane)) →
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), ell (Useq n z) * a z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), ell (U z) * a z)))
    (hRlim : ∀ (k : Fin 2) (ψ : TestFunction Ω ℝ ⊤) (a : Plane → ℝ),
      MemLp a ⊤ (volume.restrict (Ω : Set Plane)) →
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), a z * ψ z * (Rseq n z) k) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), a z * ψ z * (R z) k))) :
    CanonicalWeakDivergenceTests g p Ω U R := by
  let μ := volume.restrict (Ω : Set Plane)
  have hρ : MemLp (metricDensity g p) ⊤ μ := coefficient_memLp_top hΩ
    ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hΩt)
  have hg (l k : Fin 2) : MemLp (metricComponent g p l k) ⊤ μ :=
    coefficient_memLp_top hΩ ((metricComponent_contDiffOn g p l k).continuousOn.mono hΩt)
  have hΓ (j i l : Fin 2) : MemLp (fun z ↦ coordinateChristoffel g p z j i l) ⊤ μ :=
    coefficient_memLp_top hΩ ((christoffel_continuousOn g p j i l).mono hΩt)
  intro l ψ
  let a k z := metricDensity g p z * metricComponent g p l k z
  let b i z := metricDensity g p z * fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)
  let d i j z := metricDensity g p z * coordinateChristoffel g p z j i l * ψ z
  have ha k : MemLp (a k) ⊤ μ := hρ.mul (hg l k)
  have hb i : MemLp (b i) ⊤ μ := by
    let δ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ
    have hd : (δ : Plane → ℝ) = fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z
        (EuclideanSpace.single i 1) := by
      ext z
      simp only [δ, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply, le_top, ite_true]
    exact hρ.mul (hd ▸ δ.memLp_top)
  have hd i j : MemLp (d i j) ⊤ μ := (hρ.mul (r := ⊤) (hΓ j i l)).mul ψ.memLp_top
  let L (Q : Plane → Plane) z := metricDensity g p z *
    (∑ k : Fin 2, metricComponent g p l k z * Q z k) * ψ z
  let T (A : Plane → Plane →L[ℝ] Plane) z := metricDensity g p z * ∑ i : Fin 2,
    (A z (EuclideanSpace.single l 1)) i * fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)
  let S (A : Plane → Plane →L[ℝ] Plane) z := metricDensity g p z *
    (∑ i : Fin 2, (A z (endomorphismConnectionCoordinate g p z
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z
  have hL (Q : Plane → Plane) : L Q = fun z ↦ ∑ k : Fin 2, a k z * ψ z * Q z k := by
    funext z
    simp only [L, a, Fin.sum_univ_two]
    ring
  have hT (A : Plane → Plane →L[ℝ] Plane) :
      T A = fun z ↦ ∑ i : Fin 2, entry i l (A z) * b i z := by
    funext z
    simp only [T, b, entry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj, Fin.sum_univ_two]
    ring
  have hS (A : Plane → Plane →L[ℝ] Plane) :
      S A = fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2, entry i j (A z) * d i j z := by
    funext z
    simp only [S]
    simp_rw [apply_component (A z), connection_column]
    simp only [d, Fin.sum_univ_two]
    ring
  have hiL (Q : Plane → Plane) (hQ : Integrable Q μ) k :
      Integrable (fun z ↦ a k z * ψ z * Q z k) μ := by
    exact (((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).integrable_comp hQ).mul_of_top_left
      ((ha k).mul ψ.memLp_top)).congr (ae_of_all _ fun z ↦ mul_comm _ _)
  have hiT (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) i :
      Integrable (fun z ↦ entry i l (A z) * b i z) μ :=
    ((entry i l).integrable_comp hA).mul_of_top_left (hb i)
  have hiS (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) i j :
      Integrable (fun z ↦ entry i j (A z) * d i j z) μ :=
    ((entry i j).integrable_comp hA).mul_of_top_left (hd i j)
  have hLint (Q : Plane → Plane) (hQ : Integrable Q μ) :
      (∫ z, L Q z ∂μ) = ∑ k : Fin 2, ∫ z, a k z * ψ z * Q z k ∂μ := by
    rw [hL]
    exact integral_finsetSum _ (fun k _ ↦ hiL Q hQ k)
  have hTint (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) :
      (∫ z, T A z ∂μ) = ∑ i : Fin 2, ∫ z, entry i l (A z) * b i z ∂μ := by
    rw [hT]
    exact integral_finsetSum _ (fun i _ ↦ hiT A hA i)
  have hSint (A : Plane → Plane →L[ℝ] Plane) (hA : Integrable A μ) :
      (∫ z, S A z ∂μ) = ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ z, entry i j (A z) * d i j z ∂μ := by
    rw [hS, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hiS A hA i j))]
    congr 1
    ext i
    exact integral_finsetSum _ (fun j _ ↦ hiS A hA i j)
  have hLl : Tendsto (fun n ↦ ∫ z, L (Rseq n) z ∂μ) atTop (𝓝 (c * ∫ z, L R z ∂μ)) := by
    simp only [hLint _ (hRseq _), hLint R hR, Fin.sum_univ_two, mul_add]
    exact (hRlim 0 ψ (a 0) (ha 0)).add (hRlim 1 ψ (a 1) (ha 1))
  have hTl : Tendsto (fun n ↦ ∫ z, T (Useq n) z ∂μ) atTop (𝓝 (c * ∫ z, T U z ∂μ)) := by
    simp only [hTint _ (hUseq _), hTint U hU, Fin.sum_univ_two, mul_add]
    exact (hUlim (entry 0 l) (b 0) (hb 0)).add (hUlim (entry 1 l) (b 1) (hb 1))
  have hSl : Tendsto (fun n ↦ ∫ z, S (Useq n) z ∂μ) atTop (𝓝 (c * ∫ z, S U z ∂μ)) := by
    simp only [hSint _ (hUseq _), hSint U hU, Fin.sum_univ_two, mul_add]
    exact ((hUlim (entry 0 0) (d 0 0) (hd 0 0)).add
      (hUlim (entry 0 1) (d 0 1) (hd 0 1))).add
      ((hUlim (entry 1 0) (d 1 0) (hd 1 0)).add (hUlim (entry 1 1) (d 1 1) (hd 1 1)))
  have hLi : Integrable (L R) μ := by
    rw [hL]
    exact integrable_finsetSum _ (fun k _ ↦ hiL R hR k)
  have hTi : Integrable (T U) μ := by
    rw [hT]
    exact integrable_finsetSum _ (fun i _ ↦ hiT U hU i)
  have hSi : Integrable (S U) μ := by
    rw [hS]
    exact integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hiS U hU i j))
  refine ⟨hLi, hTi, hSi, ?_⟩
  have heq n : (∫ z, L (Rseq n) z ∂μ) =
      -(∫ z, T (Useq n) z ∂μ) - ∫ z, S (Useq n) z ∂μ := (htest n l ψ).2.2.2
  have hright : Tendsto (fun n ↦ ∫ z, L (Rseq n) z ∂μ) atTop
      (𝓝 (-(c * ∫ z, T U z ∂μ) - c * ∫ z, S U z ∂μ)) := by
    simpa only [heq] using hTl.neg.sub hSl
  have hcancel := tendsto_nhds_unique hLl hright
  have hfact : c * (∫ z, L R z ∂μ) = c * (-(∫ z, T U z ∂μ) - ∫ z, S U z ∂μ) := by
    rw [hcancel]
    ring
  exact mul_left_cancel₀ hc hfact

/-- The complementary product identity survives strong L3 and bounded
weak-star tensor limits on a relatively compact genuine canonical patch.
The weak convergence of the divergences is derived from their canonical tests
and uniform L3/2 bound. -/
theorem canonical_complementary_product_limit (g : SmoothMetric M) :
  ∀ (p : M) (Ω : TopologicalSpace.Opens Plane),
    IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
  ∀ (V : Plane → ℝ) (G : Plane → Plane)
    (P : Plane → Plane →L[ℝ] Plane) (K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
    MemLp V 3 (volume.restrict (Ω : Set Plane)) →
    MemLp G (3 / 2) (volume.restrict (Ω : Set Plane)) →
    AEStronglyMeasurable P (volume.restrict (Ω : Set Plane)) →
    MemLp K (3 / 2) (volume.restrict (Ω : Set Plane)) →
    (∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z)) →
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (P z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (K z a) * ψ z)) →
  ∀ (Vseq : ℕ → Plane → ℝ) (Pseq Wseq : ℕ → Plane → Plane →L[ℝ] Plane)
    (Dseq : ℕ → Plane → Plane) (B c : ℝ), 0 < B → c ≠ 0 →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖P z‖ ≤ B) →
    (∀ n, MemLp (Vseq n) 3 (volume.restrict (Ω : Set Plane))) →
    Tendsto (fun n ↦ eLpNorm (Vseq n - V) 3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ n, MemLp (Pseq n) 3 (volume.restrict (Ω : Set Plane))) →
    Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ n, AEStronglyMeasurable (Wseq n) (volume.restrict (Ω : Set Plane))) →
    (∀ n, ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖Wseq n z‖ ≤ B) →
    (∀ n, MemLp (Dseq n) (3 / 2) (volume.restrict (Ω : Set Plane))) →
    (∀ n, eLpNorm (Dseq n) (3 / 2) (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal B) →
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (φ : Plane → ℝ),
      Integrable φ (volume.restrict (Ω : Set Plane)) →
      Tendsto (fun n ↦ ∫ z in (Ω : Set Plane), ell (Wseq n z) * φ z) atTop
        (𝓝 (c * ∫ z in (Ω : Set Plane), ell (P z) * φ z))) →
    (∀ n, CanonicalWeakDivergenceTests g p Ω (Wseq n) (Dseq n)) →
    (∀ n, CanonicalWeakDivergenceTests g p Ω (fun z ↦ Vseq n z • Wseq n z)
      (fun z ↦ Vseq n z • Dseq n z - (2 : ℝ) • Pseq n z (Dseq n z))) →
    ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      let D := canonicalEndomorphismDivergence g p z (P z) (K z)
      let J := ((InnerProductSpace.toDual ℝ Plane) (G z)).smulRight (P z) + V z • K z
      canonicalEndomorphismDivergence g p z (V z • P z) J =
        V z • D - (2 : ℝ) • P z D := by
  intro p Ω hΩ hΩt V G P K hV hG hP hK hgradV hgradP
    Vseq Pseq Wseq Dseq B c hB hc hPb hVs hVc hPs hPc hWs hWb hDs hDb hWweak hDtests hProdtests
  let μ := volume.restrict (Ω : Set Plane)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (subset_closure (s := (Ω : Set Plane)))).trans_lt hΩ.measure_lt_top).ne
  let D z := canonicalEndomorphismDivergence g p z (P z) (K z)
  obtain ⟨hD, hDweak⟩ := canonical_divergence_tendsto_of_weakStar g p Ω hΩ hΩt P K hP hK hgradP
    Wseq Dseq B c hB hPb hWs hWb hDs hDb hWweak hDtests
  change MemLp D (3/2) μ at hD
  have hPtop : MemLp P ⊤ μ := memLp_top_of_bound hP B hPb
  have hP3 : MemLp P 3 μ := hPtop.mono_exponent le_top
  have hWtop n : MemLp (Wseq n) ⊤ μ := memLp_top_of_bound (hWs n) B (hWb n)
  let U z := V z • P z
  let Useq n z := Vseq n z • Wseq n z
  let R z := V z • D z - (2 : ℝ) • P z (D z)
  let Rseq n z := Vseq n z • Dseq n z - (2 : ℝ) • Pseq n z (Dseq n z)
  have hUseq n : Integrable (Useq n) μ := ((hVs n).smul (r := 3) (hWtop n)).integrable (by norm_num)
  have hU : Integrable U μ := (hV.smul (r := 3) hPtop).integrable (by norm_num)
  have hRaux (f : Plane → ℝ) (A : Plane → Plane →L[ℝ] Plane) (d : Plane → Plane)
      (hf : MemLp f 3 μ) (hA : MemLp A 3 μ) (hd : MemLp d (3/2) μ) :
      Integrable (fun z ↦ f z • d z - (2 : ℝ) • A z (d z)) μ := by
    exact (memLp_one_iff_integrable.mp (hf.smul hd)).sub
      ((memLp_one_iff_integrable.mp ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] Plane)).memLp_of_bilin
        1 hA hd)).smul (2 : ℝ))
  have hR : Integrable R μ := hRaux V P D hV hP3 hD
  have hRseq n : Integrable (Rseq n) μ := hRaux (Vseq n) (Pseq n) (Dseq n) (hVs n) (hPs n) (hDs n)
  have hUlim : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane → ℝ), MemLp a ⊤ μ →
      Tendsto (fun n ↦ ∫ z, ell (Useq n z) * a z ∂μ) atTop
        (𝓝 (c * ∫ z, ell (U z) * a z ∂μ)) := by
    intro ell a ha
    have h := weakstar_product_limit hB.le hVs hV hVc hWs hP hWb hPb hWweak ell ha
    convert h using 1
    · funext n
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by simp only [Useq, map_smul, smul_eq_mul]; ring
    · congr 1
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by simp only [U, map_smul, smul_eq_mul]; ring
  have hRlim : ∀ (k : Fin 2) (ψ : TestFunction Ω ℝ ⊤) (a : Plane → ℝ), MemLp a ⊤ μ →
      Tendsto (fun n ↦ ∫ z, a z * ψ z * (Rseq n z) k ∂μ) atTop
        (𝓝 (c * ∫ z, a z * ψ z * (R z) k ∂μ)) := by
    intro k ψ a ha
    have hVpair := strong_weak_product_limit hVs hV hVc hDs hD hDb
      ψ.memLp_top (hDweak ψ) (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.proj k) ha
    have hPpair j := strong_weak_product_limit hPs hP3 hPc hDs hD hDb
      ψ.memLp_top (hDweak ψ) (entry k j) (EuclideanSpace.proj j) ha
    have hiV (f : Plane → ℝ) (d : Plane → Plane)
        (hf : MemLp f 3 μ) (hd : MemLp d (3/2) μ) :
        Integrable (fun z ↦ a z * f z * (ψ z * d z k)) μ :=
      (ha.mul (r := 3) hf).integrable_mul (ψ.memLp_top.mul (r := 3/2)
        ((EuclideanSpace.proj k : Plane →L[ℝ] ℝ).comp_memLp' hd))
    have hiP (A : Plane → Plane →L[ℝ] Plane) (d : Plane → Plane)
        (hA : MemLp A 3 μ) (hd : MemLp d (3/2) μ) j :
        Integrable (fun z ↦ a z * entry k j (A z) * (ψ z * d z j)) μ :=
      (ha.mul (r := 3) ((entry k j).comp_memLp' hA)).integrable_mul (ψ.memLp_top.mul (r := 3/2)
        ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp_memLp' hd))
    have hInt (f : Plane → ℝ) (A : Plane → Plane →L[ℝ] Plane) (d : Plane → Plane)
        (hf : MemLp f 3 μ) (hA : MemLp A 3 μ) (hd : MemLp d (3/2) μ) :
        (∫ z, a z * ψ z * (f z • d z - (2 : ℝ) • A z (d z)) k ∂μ) =
          (∫ z, a z * f z * (ψ z * d z k) ∂μ) -
          2 * ∑ j : Fin 2, ∫ z, a z * entry k j (A z) * (ψ z * d z j) ∂μ := by
      have heq : (fun z ↦ a z * ψ z * (f z • d z - (2 : ℝ) • A z (d z)) k) =
          fun z ↦ a z * f z * (ψ z * d z k) -
            2 * ∑ j : Fin 2, a z * entry k j (A z) * (ψ z * d z j) := by
        funext z
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, apply_component (A z),
          Fin.sum_univ_two]
        ring
      rw [heq, integral_sub (hiV f d hf hd)
        ((integrable_finsetSum _ (fun j _ ↦ hiP A d hA hd j)).const_mul 2),
        integral_const_mul, integral_finsetSum _ (fun j _ ↦ hiP A d hA hd j)]
    change Tendsto (fun n ↦ ∫ z, a z * ψ z *
      (Vseq n z • Dseq n z - (2 : ℝ) • Pseq n z (Dseq n z)) k ∂μ) atTop
      (𝓝 (c * ∫ z, a z * ψ z * (V z • D z - (2 : ℝ) • P z (D z)) k ∂μ))
    simp only [hInt _ _ _ (hVs _) (hPs _) (hDs _), hInt V P D hV hP3 hD,
      Fin.sum_univ_two]
    convert hVpair.sub (((hPpair 0).add (hPpair 1)).const_mul 2) using 2
    congr 1
    simp only [ContinuousLinearMap.id_apply, EuclideanSpace.coe_proj, μ]
    ring
  have htest : CanonicalWeakDivergenceTests g p Ω U R :=
    tests_limit g p hΩ hΩt hc hUseq hU hRseq hR hProdtests hUlim hRlim
  obtain ⟨hVP, _, _, hJ, hjet⟩ := weak_derivative_scalar_mul_bounded_tensor
    hV hG hP hK hB.le hPb hgradV hgradP
  apply canonicalEndomorphismDivergence_eq_of_weak_tests g p (subset_closure.trans hΩt)
    (IntegrableOn.locallyIntegrableOn hU) hJ.locallyIntegrableOn
    (IntegrableOn.locallyIntegrableOn hR) (fun ell a ψ ↦ (hjet ell a ψ).2.2) htest

end CriticalPoint
