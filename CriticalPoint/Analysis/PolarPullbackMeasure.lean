module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Measure bounds for the actual polar pullback

On any finite angular annular rectangle `Ioo A B ×ˢ Ioo C D`, with `A > 0`, the
actual map `(r, θ) ↦ circleMap c r θ` pushes product Lebesgue measure forward to
a measure bounded by a finite multiple of planar Lebesgue measure. The target
measure can be restricted to any domain containing `ball c B`. This gives
integrability of generic normed-vector-valued pullbacks, a uniform L¹ bound,
and transfer of arbitrary almost-everywhere predicates, including equalities.
The hypotheses also cover empty rectangles; no ordering of the endpoints or
measurability of the containing domain is needed.

The proof uses the actual Jacobian `r` of the standard real polar map, composed
with center translation and the volume-preserving real/complex equivalence.
On an angular interval of width at most `2π`, the map is injective. The lower
radius bound gives pushforward domination by `1/A` on such a strip through the
native Jacobian change-of-variables theorem. Compactness gives a finite cover
of the bounded angular interval by strips of width `π`, and finite subadditivity
adds their bounds. Domination gives integrability and the norm-integral estimate;
absolute continuity gives almost-everywhere transfer without predicate
measurability. All measures are the original Lebesgue measures and restrictions.

Source: the polar change of variables used in Gu–Yau, `critical-points.pdf`, §5,
for every-center, almost-every-radius weak-equation slicing. This module supplies
the reusable measure-theoretic transport, with no weak derivative or circle ODE
assumption; angular weak derivatives and slicing are separate consumers.
-/

public section

open MeasureTheory Measure Set Filter Complex Real Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace CriticalPoint

private def polarReal (c : ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProd c + polarCoord.symm p

private theorem polarReal_eq (c : ℂ) (p : ℝ × ℝ) :
    Complex.equivRealProd (circleMap c p.1 p.2) = polarReal c p := by
  ext <;> simp [polarReal, circleMap, polarCoord_symm_apply]

private theorem hasFDerivAt_polarReal (c : ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (polarReal c) (fderivPolarCoordSymm p) p := by
  convert! (hasFDerivAt_polarCoord_symm p).const_add (Complex.equivRealProd c) using 1

private theorem injOn_polarReal (c : ℂ) {A B C D : ℝ} (hA : 0 < A)
    (hCD : D - C ≤ 2 * π) :
    InjOn (polarReal c) (Ioo A B ×ˢ Ioo C D) := by
  intro p hp q hq hpq
  have heq : circleMap c p.1 p.2 = circleMap c q.1 q.2 :=
    Complex.equivRealProd.injective (by simpa only [polarReal_eq] using hpq)
  have hr : p.1 = q.1 := by
    have hn := congrArg (fun z : ℂ ↦ ‖z - c‖) heq
    simpa only [circleMap_sub_center, norm_circleMap_zero,
      abs_of_pos (hA.trans hp.1.1), abs_of_pos (hA.trans hq.1.1)] using hn
  have ht : p.2 = q.2 := by
    rw [← hr] at heq
    exact eq_of_circleMap_eq (hA.trans hp.1.1).ne' (by
      rw [abs_lt]
      constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]) heq
  exact Prod.ext hr ht

private theorem map_polarReal_le (c : ℂ) {A B C D : ℝ} (hA : 0 < A)
    (hCD : D - C ≤ 2 * π) :
    Measure.map (polarReal c) (volume.restrict (Ioo A B ×ˢ Ioo C D)) ≤
      (ENNReal.ofReal A)⁻¹ • volume.restrict (polarReal c '' (Ioo A B ×ˢ Ioo C D)) := by
  let s := Ioo A B ×ˢ Ioo C D
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
  have hm : Measurable (polarReal c) :=
    ((continuous_const).add continuous_polarCoord_symm).measurable
  have hlow : (ENNReal.ofReal A) • volume.restrict s ≤
      (volume.restrict s).withDensity (fun p ↦ ENNReal.ofReal |(fderivPolarCoordSymm p).det|) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hs] with p hp
    rw [det_fderivPolarCoordSymm, abs_of_pos (hA.trans hp.1.1)]
    exact ENNReal.ofReal_le_ofReal hp.1.1.le
  have hlow' := Measure.map_mono hlow hm
  rw [Measure.map_smul _ hm.aemeasurable,
    map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet
      (fun p _ ↦ (hasFDerivAt_polarReal c p).hasFDerivWithinAt)
      (injOn_polarReal c hA hCD)] at hlow'
  have hA0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
  calc
    _ = (ENNReal.ofReal A)⁻¹ • ((ENNReal.ofReal A) •
        Measure.map (polarReal c) (volume.restrict s)) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := by gcongr

private theorem measurable_polarMap (c : ℂ) :
    Measurable (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) := by
  unfold circleMap
  fun_prop

private theorem map_circleMap_le_of_angle (c : ℂ) {Ω : Set ℂ} {A B C D : ℝ}
    (hA : 0 < A) (hCD : D - C ≤ 2 * π) (hball : ball c B ⊆ Ω) :
    Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
        (volume.restrict (Ioo A B ×ˢ Ioo C D)) ≤
      (ENNReal.ofReal A)⁻¹ • volume.restrict Ω := by
  let e := Complex.measurableEquivRealProd.symm
  have he : Measurable e := e.measurable
  have hp : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hsub : polarReal c '' (Ioo A B ×ˢ Ioo C D) ⊆ e ⁻¹' Ω := by
    rintro _ ⟨p, hp, rfl⟩
    have hid : e (polarReal c p) = circleMap c p.1 p.2 := by
      rw [← polarReal_eq]
      exact Complex.equivRealProd.symm_apply_apply _
    change e (polarReal c p) ∈ Ω
    rw [hid]
    apply hball
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
      abs_of_pos (hA.trans hp.1.1)]
    exact hp.1.2
  have hre : Measure.map e (volume.restrict (e ⁻¹' Ω)) = volume.restrict Ω := by
    rw [← e.restrict_map, hp.map_eq]
  have hmap : Measure.map e (volume.restrict (polarReal c '' (Ioo A B ×ˢ Ioo C D))) ≤
      volume.restrict Ω := by
    rw [← hre]
    exact Measure.map_mono (Measure.restrict_mono hsub le_rfl) he
  have heq : (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) = e ∘ polarReal c := by
    funext p
    change circleMap c p.1 p.2 = Complex.equivRealProd.symm (polarReal c p)
    rw [← polarReal_eq]
    exact (Complex.equivRealProd.symm_apply_apply _).symm
  rw [heq, ← Measure.map_map he (by
    exact ((continuous_const).add continuous_polarCoord_symm).measurable)]
  calc
    _ ≤ Measure.map e ((ENNReal.ofReal A)⁻¹ •
        volume.restrict (polarReal c '' (Ioo A B ×ˢ Ioo C D))) :=
      Measure.map_mono (map_polarReal_le c hA hCD) he
    _ = (ENNReal.ofReal A)⁻¹ • Measure.map e
        (volume.restrict (polarReal c '' (Ioo A B ×ˢ Ioo C D))) :=
      Measure.map_smul _ he.aemeasurable
    _ ≤ _ := by gcongr

/-- On a finite angular annular rectangle with lower radius `A > 0`, the
pushforward by the actual polar map is dominated by a finite multiple of planar
Lebesgue measure restricted to any domain containing `ball c B`. The constant
is independent of every function later pulled back. -/
theorem exists_circleMap_measure_bound (c : ℂ) {Ω : Set ℂ} (A B C D : ℝ)
    (hA : 0 < A) (hball : ball c B ⊆ Ω) :
    ∃ K : ℝ≥0, Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
        (volume.restrict (Ioo A B ×ˢ Ioo C D)) ≤
      (K : ℝ≥0∞) • volume.restrict Ω := by
  classical
  let U : ℝ → Set ℝ := fun t ↦ Ioo (t - π / 2) (t + π / 2)
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ ↦ isOpen_Ioo) (by
    intro t _
    refine mem_iUnion.mpr ⟨t, ?_⟩
    exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ :
      Icc C D ⊆ ⋃ t, U t)
  let S : ℝ → Set (ℝ × ℝ) := fun t ↦ Ioo A B ×ˢ U t
  have hcov : Ioo A B ×ˢ Ioo C D ⊆ ⋃ t ∈ T, S t := by
    intro p hp
    obtain ⟨t, htT, hpt⟩ := mem_iUnion₂.mp (hT ⟨hp.2.1.le, hp.2.2.le⟩)
    exact mem_iUnion₂.mpr ⟨t, htT, hp.1, hpt⟩
  let k : ℝ≥0∞ := (ENNReal.ofReal A)⁻¹
  have hk : k ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA).ne'
  refine ⟨∑ _t ∈ T, k.toNNReal, ?_⟩
  have hm := measurable_polarMap c
  calc
    _ ≤ Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
        (volume.restrict (⋃ t ∈ T, S t)) :=
      Measure.map_mono (Measure.restrict_mono hcov le_rfl) hm
    _ ≤ Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
        (∑ t ∈ T, volume.restrict (S t)) := by
      apply Measure.map_mono _ hm
      rw [← Measure.sum_coe_finset]
      exact Measure.restrict_biUnion_le T.countable_toSet
    _ = ∑ t ∈ T, Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
        (volume.restrict (S t)) := Measure.map_finset_sum hm.aemeasurable
    _ ≤ ∑ _t ∈ T, k • volume.restrict Ω := by
      apply Finset.sum_le_sum
      intro t _
      exact map_circleMap_le_of_angle c hA (by linarith [pi_pos]) hball
    _ = _ := by
      rw [← Finset.sum_smul]
      congr 1
      simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_toNNReal hk]

/-- Any integrable normed-vector-valued planar function pulls back to an
integrable function on a finite angular annular rectangle away from radius zero. -/
theorem integrableOn_comp_circleMap {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {Ω : Set ℂ} (hf : IntegrableOn f Ω) (c : ℂ)
    {A B C D : ℝ} (hA : 0 < A) (hball : ball c B ⊆ Ω) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (circleMap c p.1 p.2))
      (Ioo A B ×ˢ Ioo C D) := by
  obtain ⟨K, hK⟩ := exists_circleMap_measure_bound c A B C D hA hball
  have hfi : Integrable f (Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
      (volume.restrict (Ioo A B ×ˢ Ioo C D))) :=
    (hf.smul_measure ENNReal.coe_ne_top).mono_measure hK
  exact hfi.comp_measurable (measurable_polarMap c)

/-- Every planar almost-everywhere predicate pulls back almost everywhere on
a finite angular annular rectangle away from radius zero. No measurability
assumption on the predicate is needed. -/
theorem ae_comp_circleMap {Ω : Set ℂ} {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂volume.restrict Ω, P z) (c : ℂ)
    {A B C D : ℝ} (hA : 0 < A) (hball : ball c B ⊆ Ω) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo A B ×ˢ Ioo C D), P (circleMap c p.1 p.2) := by
  obtain ⟨K, hK⟩ := exists_circleMap_measure_bound c A B C D hA hball
  have hq : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
      (volume.restrict (Ioo A B ×ˢ Ioo C D)) (volume.restrict Ω) :=
    ⟨measurable_polarMap c, Measure.absolutelyContinuous_of_le_smul hK⟩
  exact hq.ae hP

/-- A finite nonnegative constant bounds the L¹ norm of every polar pullback
on the fixed annular rectangle by the original planar L¹ norm. The constant is
chosen before the function, so this also transfers L¹ convergence. -/
theorem exists_integral_norm_comp_circleMap_le {E : Type*} [NormedAddCommGroup E]
    (c : ℂ) {Ω : Set ℂ} (A B C D : ℝ) (hA : 0 < A) (hball : ball c B ⊆ Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℂ → E), IntegrableOn f Ω →
      (∫ p : ℝ × ℝ in Ioo A B ×ˢ Ioo C D, ‖f (circleMap c p.1 p.2)‖) ≤
        K * ∫ z in Ω, ‖f z‖ := by
  obtain ⟨K, hK⟩ := exists_circleMap_measure_bound c A B C D hA hball
  refine ⟨K, K.coe_nonneg, fun f hf ↦ ?_⟩
  have hfn := hf.norm.smul_measure (c := (K : ℝ≥0∞)) ENNReal.coe_ne_top
  have hfi := hfn.mono_measure hK
  calc
    _ = ∫ z, ‖f z‖ ∂Measure.map (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2)
        (volume.restrict (Ioo A B ×ˢ Ioo C D)) :=
      (integral_map (measurable_polarMap c).aemeasurable hfi.aestronglyMeasurable).symm
    _ ≤ ∫ z, ‖f z‖ ∂(K : ℝ≥0∞) • volume.restrict Ω :=
      integral_mono_measure hK (ae_of_all _ (fun z ↦ norm_nonneg (f z))) hfn
    _ = _ := by rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

end CriticalPoint
