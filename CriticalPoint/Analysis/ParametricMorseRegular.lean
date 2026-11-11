module

public import CriticalPoint.Geometry.Surface
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import CriticalPoint.Analysis.LocalParameterSard
import CriticalPoint.Geometry.ChartHessianNondegeneracy
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Finite-parameter Morse and regular-zero transversality

Let `U(t,x)` be a scalar family on a compact smooth surface, with smooth spatial
slices on an open neighborhood of parameter zero and joint C² regularity in
actual manifold charts. Suppose parameter derivatives span the spatial
cotangent space at each base critical point, and span the full first jet at
each base nodal critical point. Every parameter neighborhood of zero then
contains a slice that is Morse and has zero as a regular value. For finitely
many such families, a single open neighborhood of zero has almost every
parameter simultaneously good for all families, with respect to actual
Euclidean volume. The metric and its smooth Riemannian bundle instance are the
caller's throughout; the Hessian is the actual Levi-Civita Hessian. The
smooth-slice hypothesis supplies the C∞ regularity included in `IsMorse`
without requiring C∞ parameter dependence.

Joint C² regularity makes the chart differential and full first jet C¹.
Parameter rank implies total rank, so the local parameter Sard theorem gives
almost-everywhere slice regularity near each base critical point. For the full
first jet, its three-dimensional target exceeds the two spatial dimensions;
surjectivity of the spatial derivative is impossible, excluding nodal critical
points. Continuity treats the complementary base points. The coordinate
Hessian comparison converts the differential's slice regularity into intrinsic
Hessian nondegeneracy. Pulling neighborhoods back through the actual charts
and taking a finite compactness subcover produces one common parameter
neighborhood and a full-measure set of good parameters. Shrink to an open
neighborhood and take finite intersections of these neighborhoods and
full-measure conditions for a finite family. Intersecting also with the given
parameter domain handles an empty family. Euclidean volume has full support,
so the simultaneous good set meets every neighborhood of zero.

Source: the finite-dimensional transversality ingredient for Uhlenbeck's
genericity theorem cited in Gu–Yau, `critical-points.pdf`, p. 2; §2.1 uses the
actual metric Hessian to define Morse eigenfunctions. This module establishes
the parameter theorem; the eigenfunction and metric-topology applications
supply its family and rank hypotheses separately.
-/

open Bundle Filter Function Set MeasureTheory Module
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private abbrev Parameter (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

variable {n : ℕ}

private def scalarChart (U : Parameter n → M → ℝ) (p : M) (q : Parameter n × Plane) : ℝ :=
  U q.1 ((extChartAt model p).symm q.2)

private def differentialChart (U : Parameter n → M → ℝ) (p : M)
    (q : Parameter n × Plane) : Plane →L[ℝ] ℝ :=
  fderiv ℝ (U q.1 ∘ (extChartAt model p).symm) q.2

private def firstJetChart (U : Parameter n → M → ℝ) (p : M)
    (q : Parameter n × Plane) : ℝ × (Plane →L[ℝ] ℝ) :=
  (scalarChart U p q, differentialChart U p q)

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem differentialChart_contDiffAt
    (U : Parameter n → M → ℝ) (p : M) (q : Parameter n × Plane)
    (hU : ContDiffAt ℝ 2 (scalarChart U p) q) :
    ContDiffAt ℝ 1 (differentialChart U p) q := by
  have hG : ContDiffAt ℝ 2
      (fun r : (Parameter n × Plane) × Plane ↦ scalarChart U p (r.1.1, r.2))
      (q, q.2) :=
    hU.comp (q, q.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hG.fderiv contDiffAt_snd (by norm_num)

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem firstJetChart_contDiffAt
    (U : Parameter n → M → ℝ) (p : M) (q : Parameter n × Plane)
    (hU : ContDiffAt ℝ 2 (scalarChart U p) q) :
    ContDiffAt ℝ 1 (firstJetChart U p) q :=
  (hU.of_le (by norm_num)).prodMk (differentialChart_contDiffAt U p q hU)

private theorem surjective_full_derivative_of_parameter
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Parameter n × E → F} {t : Parameter n} {x : E}
    (hf : DifferentiableAt ℝ f (t, x))
    (hs : Function.Surjective (fderiv ℝ (fun q ↦ f (q, x)) t)) :
    Function.Surjective (fderiv ℝ f (t, x)) := by
  have hd := hf.hasFDerivAt.comp t
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t))
  intro v
  obtain ⟨w, hw⟩ := hs v
  refine ⟨(w, 0), ?_⟩
  have heq := hd.fderiv
  simp only [Function.comp_def, id_eq] at heq
  rw [heq] at hw
  simpa using hw

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem chart_differential_eq
    (u : M → ℝ) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    fderiv ℝ (u ∘ (extChartAt model p).symm) z =
      (mfderiv model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)).comp
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z)) := by
  have heq : chartScalarLocalization p u =ᶠ[𝓝 z] u ∘ (extChartAt model p).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    dsimp only [chartScalarLocalization, Function.comp_apply]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  rw [← heq.fderiv_eq]
  exact (hasFDerivAt_chartScalarLocalization p u hz hu).fderiv

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem chart_differential_zero_iff
    (u : M → ℝ) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    fderiv ℝ (u ∘ (extChartAt model p).symm) z = 0 ↔
      (extChartAt model p).symm z ∈ criticalSet u := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let e := τ.continuousLinearEquivAt ℝ ((extChartAt model p).symm z) hx
  rw [chart_differential_eq u p hz hu]
  change (mfderiv model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)).comp
      (τ.symmL ℝ ((extChartAt model p).symm z)) = 0 ↔
    mfderiv model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z) = 0
  rw [← τ.symm_continuousLinearEquivAt_eq' hx]
  constructor
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := e.symm.surjective v
    exact congrArg (fun L : Plane →L[ℝ] ℝ ↦ L w) h
  · intro h
    simp only [h, ContinuousLinearMap.zero_comp]

private theorem finrank_plane_dual : finrank ℝ (Plane →L[ℝ] ℝ) = 2 := by
  have h := (InnerProductSpace.toDual ℝ Plane).toLinearEquiv.finrank_eq
  simpa using h.symm

private theorem not_surjective_first_jet_derivative
    (F : Plane → ℝ × (Plane →L[ℝ] ℝ)) (x : Plane) :
    ¬ Function.Surjective (fderiv ℝ F x) := by
  intro h
  have hr := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ F x).toLinearMap) h
  simp only [Module.finrank_prod, Module.finrank_self, finrank_plane_dual,
    finrank_euclideanSpace_fin] at hr
  omega

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem local_chart_good
    (U : Parameter n → M → ℝ) (p : M)
    (hU : ContDiffAt ℝ 2 (scalarChart U p) (0, extChartAt model p p))
    (hsmooth : ContMDiff model 𝓘(ℝ, ℝ) ∞ (U 0))
    (hd : p ∈ criticalSet (U 0) →
      Function.Surjective (fderiv ℝ
        (fun t ↦ differentialChart U p (t, extChartAt model p p)) 0))
    (hj : p ∈ criticalSet (U 0) → U 0 p = 0 →
      Function.Surjective (fderiv ℝ
        (fun t ↦ firstJetChart U p (t, extChartAt model p p)) 0)) :
    ∃ W : Set (Parameter n × Plane), W ∈ 𝓝 (0, extChartAt model p p) ∧
      ∀ᵐ t : Parameter n ∂volume, ∀ z : Plane, (t, z) ∈ W →
        (differentialChart U p (t, z) = 0 →
          Function.Surjective (fderiv ℝ (fun w ↦ differentialChart U p (t, w)) z)) ∧
        firstJetChart U p (t, z) ≠ 0 := by
  classical
  let z₀ := extChartAt model p p
  have hD := differentialChart_contDiffAt U p (0, z₀) hU
  have hJ := firstJetChart_contDiffAt U p (0, z₀) hU
  have hcrit : differentialChart U p (0, z₀) = 0 ↔ p ∈ criticalSet (U 0) := by
    have h := chart_differential_zero_iff (U 0) p
      (mem_extChartAt_target (I := model) p)
      (by simpa using (hsmooth p).mdifferentiableAt (by simp))
    simpa only [differentialChart, z₀, extChartAt_to_inv] using h
  by_cases hp : p ∈ criticalSet (U 0)
  · obtain ⟨W₁, hW₁open, hW₁, hW₁good⟩ := exists_local_ae_surjective_slice_fderiv
      (differentialChart U p) 0 z₀ hD
      (surjective_full_derivative_of_parameter (hD.differentiableAt (by norm_num)) (hd hp))
      (by simp [finrank_plane_dual])
    have hd0 := hcrit.mpr hp
    obtain ⟨W₂, hW₂, hW₂good⟩ :
        ∃ W₂ : Set (Parameter n × Plane), W₂ ∈ 𝓝 (0, z₀) ∧
          ∀ᵐ t : Parameter n ∂volume, ∀ z : Plane, (t, z) ∈ W₂ →
            firstJetChart U p (t, z) ≠ 0 := by
      by_cases hu0 : U 0 p = 0
      · have hj0 : firstJetChart U p (0, z₀) = 0 := by
          simp only [firstJetChart, scalarChart, z₀, extChartAt_to_inv, hu0]
          exact Prod.ext rfl hd0
        obtain ⟨W, hWopen, hW, hWgood⟩ := exists_local_ae_surjective_slice_fderiv
          (firstJetChart U p) 0 z₀ hJ
          (surjective_full_derivative_of_parameter (hJ.differentiableAt (by norm_num))
            (hj hp hu0))
          (by simp [Module.finrank_prod, finrank_plane_dual])
        refine ⟨W, hWopen.mem_nhds hW, ?_⟩
        filter_upwards [hWgood] with t ht
        intro z hz hzero
        exact not_surjective_first_jet_derivative (fun w ↦ firstJetChart U p (t, w)) z
          (ht z hz (hzero.trans hj0.symm))
      · have hj0 : firstJetChart U p (0, z₀) ≠ 0 := by
          intro heq
          apply hu0
          simpa only [firstJetChart, scalarChart, z₀, extChartAt_to_inv, Prod.fst_zero] using
            congrArg Prod.fst heq
        exact ⟨{q | firstJetChart U p q ≠ 0},
          hJ.continuousAt.preimage_mem_nhds (compl_singleton_mem_nhds hj0),
          Filter.Eventually.of_forall (fun _ _ h ↦ h)⟩
    refine ⟨W₁ ∩ W₂, inter_mem (hW₁open.mem_nhds hW₁) hW₂, ?_⟩
    filter_upwards [hW₁good, hW₂good] with t ht₁ ht₂
    intro z hz
    exact ⟨fun hzero ↦ ht₁ z hz.1 (hzero.trans hd0.symm), ht₂ z hz.2⟩
  · have hd0 : differentialChart U p (0, z₀) ≠ 0 := fun h ↦ hp (hcrit.mp h)
    refine ⟨{q | differentialChart U p q ≠ 0},
      hD.continuousAt.preimage_mem_nhds (compl_singleton_mem_nhds hd0), ?_⟩
    filter_upwards [] with t
    intro z hz
    refine ⟨fun hzero ↦ (hz hzero).elim, ?_⟩
    intro hjzero
    exact hz (congrArg Prod.snd hjzero)

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem nonzero_differential_surjective
    (u : M → ℝ) (x : M) (h : mfderiv model 𝓘(ℝ, ℝ) u x ≠ 0) :
    Function.Surjective (mfderiv model 𝓘(ℝ, ℝ) u x) := by
  apply LinearMap.surjective (f := (mfderiv model 𝓘(ℝ, ℝ) u x).toLinearMap)
  intro hz
  apply h
  exact ContinuousLinearMap.coe_injective hz

private theorem local_surface_good
    (U : Parameter n → M → ℝ) (Ω : Set (Parameter n))
    (hsmooth : ∀ t ∈ Ω, ContMDiff model 𝓘(ℝ, ℝ) ∞ (U t))
    (hΩ : Ω ∈ 𝓝 0) (p : M)
    (hU : ContDiffAt ℝ 2 (scalarChart U p) (0, extChartAt model p p))
    (hd : p ∈ criticalSet (U 0) →
      Function.Surjective (fderiv ℝ
        (fun t ↦ differentialChart U p (t, extChartAt model p p)) 0))
    (hj : p ∈ criticalSet (U 0) → U 0 p = 0 →
      Function.Surjective (fderiv ℝ
        (fun t ↦ firstJetChart U p (t, extChartAt model p p)) 0)) :
    ∃ A : Set (Parameter n), A ∈ 𝓝 0 ∧ ∃ V : Set M, V ∈ 𝓝 p ∧
      ∀ᵐ t : Parameter n ∂volume, t ∈ A → t ∈ Ω → ∀ x ∈ V,
        (x ∈ criticalSet (U t) → Function.Bijective (hessian (U t) x)) ∧
        (U t x = 0 → Function.Surjective (mfderiv model 𝓘(ℝ, ℝ) (U t) x)) := by
  obtain ⟨W, hW, hWgood⟩ := local_chart_good U p hU
    (hsmooth 0 (mem_of_mem_nhds hΩ)) hd hj
  have hmap : ContinuousAt (fun q : Parameter n × M ↦ (q.1, extChartAt model p q.2)) (0, p) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := model) p).comp continuousAt_snd)
  have hpre : {q : Parameter n × M | (q.1, extChartAt model p q.2) ∈ W} ∈ 𝓝 (0, p) :=
    hmap.preimage_mem_nhds hW
  rw [nhds_prod_eq] at hpre
  obtain ⟨A, hA, V, hV, hAV⟩ := Filter.mem_prod_iff.mp hpre
  refine ⟨A, hA, V ∩ (extChartAt model p).source,
    inter_mem hV (extChartAt_source_mem_nhds (I := model) p), ?_⟩
  filter_upwards [hWgood] with t ht
  intro htA htΩ x hx
  let z := extChartAt model p x
  have hz : z ∈ (extChartAt model p).target := (extChartAt model p).map_source hx.2
  have hinv : (extChartAt model p).symm z = x := (extChartAt model p).left_inv hx.2
  have hs : MDifferentiableAt model 𝓘(ℝ, ℝ) (U t) ((extChartAt model p).symm z) :=
    (hsmooth t htΩ _).mdifferentiableAt (by simp)
  have hWmem : (t, z) ∈ W := hAV (show (t, x) ∈ A ×ˢ V from ⟨htA, hx.1⟩)
  have hgood := ht z hWmem
  have hcrit : differentialChart U p (t, z) = 0 ↔ x ∈ criticalSet (U t) := by
    simpa only [differentialChart, hinv] using chart_differential_zero_iff (U t) p hz hs
  constructor
  · intro hc
    have hH := (hessian_bijective_iff_chart_second_derivative_surjective
      (U t) (hsmooth t htΩ) p z hz (by simpa only [hinv] using hc)).mpr
        (hgood.1 (hcrit.mpr hc))
    exact hinv ▸ hH
  · intro hxzero
    apply nonzero_differential_surjective
    intro hc
    apply hgood.2
    change (scalarChart U p (t, z), differentialChart U p (t, z)) = (0, 0)
    apply Prod.ext
    · simpa only [scalarChart, hinv] using hxzero
    · exact hcrit.mpr hc

/-- Compactness gives one open parameter neighborhood on which almost every slice is good. -/
private theorem ae_morse_regular_near_zero [CompactSpace M]
    (U : EuclideanSpace ℝ (Fin n) → M → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩopen : IsOpen Ω) (hΩzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    (hsmooth : ∀ t ∈ Ω, ContMDiff model 𝓘(ℝ, ℝ) ∞ (U t))
    (hU : ∀ p : M, ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ U q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target))
    (hd : ∀ p ∈ criticalSet (U 0),
      Function.Surjective (fderiv ℝ
        (fun t ↦ fderiv ℝ (U t ∘ (extChartAt model p).symm) (extChartAt model p p)) 0))
    (hj : ∀ p ∈ criticalSet (U 0), U 0 p = 0 →
      Function.Surjective (fderiv ℝ
        (fun t ↦ (U t p,
          fderiv ℝ (U t ∘ (extChartAt model p).symm) (extChartAt model p p))) 0)) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), IsOpen A ∧ 0 ∈ A ∧ A ⊆ Ω ∧
      ∀ᵐ t : EuclideanSpace ℝ (Fin n) ∂volume,
        t ∈ A → IsMorse (U t) ∧ ZeroIsRegular (U t) := by
  classical
  have hΩ : Ω ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := hΩopen.mem_nhds hΩzero
  have hloc (p : M) := local_surface_good U Ω hsmooth hΩ p
    ((hU p).contDiffAt ((hΩopen.prod (isOpen_extChartAt_target (I := model) p)).mem_nhds
      ⟨hΩzero, mem_extChartAt_target (I := model) p⟩)) (hd p) (by
        simpa only [firstJetChart, scalarChart, differentialChart, extChartAt_to_inv] using hj p)
  choose A hA V hV hgood using hloc
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover V hV
  have hAe : ∀ᵐ t : EuclideanSpace ℝ (Fin n) ∂volume, ∀ p ∈ s,
      t ∈ A p → t ∈ Ω → ∀ x ∈ V p,
        (x ∈ criticalSet (U t) → Function.Bijective (hessian (U t) x)) ∧
        (U t x = 0 → Function.Surjective (mfderiv model 𝓘(ℝ, ℝ) (U t) x)) := by
    exact (Filter.eventually_all_finset s).mpr (fun p _ ↦ hgood p)
  have hnbhd : Ω ∩ ⋂ p ∈ s, A p ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    inter_mem hΩ (Filter.biInter_finset_mem s |>.mpr (fun p _ ↦ hA p))
  obtain ⟨B, hBsub, hBopen, hBzero⟩ := mem_nhds_iff.mp hnbhd
  refine ⟨B, hBopen, hBzero, fun _ ht ↦ (hBsub ht).1, ?_⟩
  filter_upwards [hAe] with t htgood
  intro htB
  have ht := hBsub htB
  refine ⟨⟨hsmooth t ht.1, ?_⟩, ?_⟩
  · intro x hx
    have hxcover : x ∈ ⋃ p ∈ s, V p := by rw [hs]; trivial
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp hxcover
    exact (htgood p hps (mem_iInter₂.mp ht.2 p hps) ht.1 x hxp).1 hx
  · intro x hx
    have hxcover : x ∈ ⋃ p ∈ s, V p := by rw [hs]; trivial
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp hxcover
    exact (htgood p hps (mem_iInter₂.mp ht.2 p hps) ht.1 x hxp).2 hx

/-- Arbitrarily small parameters give a smooth Morse slice with zero regular,
provided the parameter directions span the spatial differential at base critical
points and the full first jet at base nodal critical points. -/
public theorem exists_morse_regular_parameter [CompactSpace M]
    (U : EuclideanSpace ℝ (Fin n) → M → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩopen : IsOpen Ω) (hΩzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    (hsmooth : ∀ t ∈ Ω, ContMDiff model 𝓘(ℝ, ℝ) ∞ (U t))
    (hU : ∀ p : M, ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ U q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target))
    (hd : ∀ p ∈ criticalSet (U 0),
      Function.Surjective (fderiv ℝ
        (fun t ↦ fderiv ℝ (U t ∘ (extChartAt model p).symm) (extChartAt model p p)) 0))
    (hj : ∀ p ∈ criticalSet (U 0), U 0 p = 0 →
      Function.Surjective (fderiv ℝ
        (fun t ↦ (U t p,
          fderiv ℝ (U t ∘ (extChartAt model p).symm) (extChartAt model p p))) 0)) :
    ∀ N ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ∃ t ∈ N, t ∈ Ω ∧ IsMorse (U t) ∧ ZeroIsRegular (U t) := by
  obtain ⟨A, hAopen, hAzero, hAsub, hAe⟩ :=
    ae_morse_regular_near_zero U Ω hΩopen hΩzero hsmooth hU hd hj
  intro N hN
  obtain ⟨t, htgood, ht⟩ := (volume.dense_of_ae hAe).inter_nhds_nonempty
    (inter_mem hN (hAopen.mem_nhds hAzero))
  exact ⟨t, ht.1, hAsub ht.2, htgood ht.2⟩

/-- For finitely many smooth scalar families satisfying the base critical and
nodal-critical parameter rank hypotheses, one open neighborhood of zero has
almost every parameter simultaneously Morse and regular at zero in every family.
The finite index type may be empty. -/
public theorem ae_morse_regular_finite_family_near_zero [CompactSpace M]
    {I : Type*} [Finite I]
    (U : I → EuclideanSpace ℝ (Fin n) → M → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩopen : IsOpen Ω) (hΩzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    (hsmooth : ∀ i t, t ∈ Ω → ContMDiff model 𝓘(ℝ, ℝ) ∞ (U i t))
    (hU : ∀ i (p : M), ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ U i q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target))
    (hd : ∀ i p, p ∈ criticalSet (U i 0) →
      Function.Surjective (fderiv ℝ
        (fun t ↦ fderiv ℝ (U i t ∘ (extChartAt model p).symm) (extChartAt model p p)) 0))
    (hj : ∀ i p, p ∈ criticalSet (U i 0) → U i 0 p = 0 →
      Function.Surjective (fderiv ℝ
        (fun t ↦ (U i t p,
          fderiv ℝ (U i t ∘ (extChartAt model p).symm) (extChartAt model p p))) 0)) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), IsOpen A ∧ 0 ∈ A ∧ A ⊆ Ω ∧
      ∀ᵐ t : EuclideanSpace ℝ (Fin n) ∂volume,
        t ∈ A → ∀ i, IsMorse (U i t) ∧ ZeroIsRegular (U i t) := by
  classical
  have hfamily (i : I) := ae_morse_regular_near_zero (U i) Ω hΩopen hΩzero
    (hsmooth i) (hU i) (hd i) (hj i)
  choose A hAopen hAzero _hAsub hAe using hfamily
  refine ⟨Ω ∩ ⋂ i, A i, hΩopen.inter (isOpen_iInter_of_finite hAopen),
    ⟨hΩzero, mem_iInter.mpr hAzero⟩, fun _ ht ↦ ht.1, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hAe] with t ht
  intro htA i
  exact ht i (mem_iInter.mp htA.2 i)

end CriticalPoint
