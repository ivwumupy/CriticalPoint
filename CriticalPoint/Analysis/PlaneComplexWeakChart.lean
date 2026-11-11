module

public import CriticalPoint.Geometry.Surface
public import CriticalPoint.Analysis.WeakGradientChartEnergyL1
public import CriticalPoint.Analysis.WeakTensorChartChange
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic

/-!
# L1 weak data from the model plane to complex coordinates

A smooth partial diffeomorphism from the native Euclidean model `Plane` to ℂ
transports an L1 scalar, its L1 weak gradient, an L1 endomorphism, and its L1
operator-valued weak jet. On every target disk with closed ball contained in
the chart target, the transported fields are L1 and satisfy the genuine compact
smooth test identities. The scalar includes an arbitrary smooth additive shift;
its gradient is the adjoint inverse derivative plus the Riesz gradient of that
shift. Local O(m) squared-gradient bounds on strict positive-integer scalar
sublevels are preserved. The tensor jet is identified pointwise with the full
three-term chain and product formula using the original weak jet.

Factor the chart through `Complex.orthonormalBasisOneI.repr.symm`. This linear
isometry preserves the native volumes, balls and norms. Pulling compact tests
back along it gives the scalar and tensor weak identities; continuous linear
maps on the tensor and jet fibers preserve L1. Its constant derivatives cancel
in the actual first and second chart derivatives. The complex-coordinate
results `local_truncated_energy_comp_openPartialHomeomorph_l1` and
`weak_derivative_conjugate_comp_chart` then supply the local integrability,
energy and weak identities. Restricting compact tests to the selected disk
changes neither pairing. No smoothness of the original weak fields or higher
integrability is assumed.

This is the analytic coordinate transfer used in Gu--Yau,
`critical-points.pdf`, §5.1 pp.16–17 and the truncated-energy step of
Theorem 5.4 pp.18–19. All measures and operator norms remain native. Geometric
consumers retain the actual manifold, smooth metric, Levi-Civita operators,
Riemannian volume and smooth metric topology.
-/

public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

local instance planeComplexChartPlaneEndGroup : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance planeComplexChartPlaneEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance planeComplexChartPlaneJetGroup : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance planeComplexChartPlaneJetSpace : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance planeComplexChartComplexEndGroup : NormedAddCommGroup (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance planeComplexChartComplexEndSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance planeComplexChartPlaneToComplexGroup : NormedAddCommGroup (Plane →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance planeComplexChartPlaneToComplexSpace : NormedSpace ℝ (Plane →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace
local instance planeComplexChartComplexToPlaneGroup : NormedAddCommGroup (ℂ →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance planeComplexChartComplexToPlaneSpace : NormedSpace ℝ (ℂ →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance planeComplexChartComplexJetGroup : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance planeComplexChartComplexJetSpace : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedSpace

private theorem restrict_complex_weak_test
    {Ω U : TopologicalSpace.Opens ℂ} (hU : U ≤ Ω)
    {f : ℂ → ℝ} {k : ℂ → ℂ → ℝ}
    (hweak : ∀ (a : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in (Ω : Set ℂ), k x a * ψ x)) :
    ∀ (a : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in (U : Set ℂ), k x a * ψ x) := by
  intro a ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have hL (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, f x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        ∫ x : ℂ, f x * fderiv ℝ (ψ : ℂ → ℝ) x a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs (ψ.tsupport_subset h))),
      zero_apply, mul_zero]
  have hR (s : Set ℂ) (hs : (U : Set ℂ) ⊆ s) :
      (∫ x in s, k x a * ψ x) = ∫ x : ℂ, k x a * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl (fun h ↦ hx (hs h)), Pi.zero_apply, mul_zero]
  have h := hweak a ψΩ
  change (∫ x in (Ω : Set ℂ), f x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
    -(∫ x in (Ω : Set ℂ), k x a * ψ x) at h
  rwa [hL _ hU, hR _ hU, ← hL _ Subset.rfl, ← hR _ Subset.rfl] at h

private theorem isometry_weak_test
    (I : Plane ≃ₗᵢ[ℝ] ℂ) (U : TopologicalSpace.Opens Plane)
    (f : Plane → ℝ) (k : Plane → Plane → ℝ)
    (hw : ∀ (a : Plane) (ψ : TestFunction U ℝ ⊤),
      (∫ x in (U : Set Plane), f x * fderiv ℝ (ψ : Plane → ℝ) x a) =
        -(∫ x in (U : Set Plane), k x a * ψ x)) :
    ∀ (a : ℂ) (ψ : TestFunction ⟨I.symm ⁻¹' (U : Set Plane),
        U.isOpen.preimage I.symm.continuous⟩ ℝ ⊤),
      (∫ x in I.symm ⁻¹' (U : Set Plane),
        f (I.symm x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
      -(∫ x in I.symm ⁻¹' (U : Set Plane), k (I.symm x) (I.symm a) * ψ x) := by
  intro a ψ
  let η : TestFunction U ℝ ⊤ :=
    ⟨(ψ : ℂ → ℝ) ∘ I, ψ.contDiff.comp I.contDiff,
      ψ.hasCompactSupport.comp_homeomorph I.toHomeomorph, by
        intro x hx
        have hx' : I x ∈ tsupport (ψ : ℂ → ℝ) :=
          (tsupport_comp_subset_preimage _ I.continuous) hx
        have hxU : I.symm (I x) ∈ (U : Set Plane) := ψ.tsupport_subset hx'
        simpa only [I.symm_apply_apply] using hxU⟩
  have hD (x : Plane) : fderiv ℝ (η : Plane → ℝ) x (I.symm a) =
      fderiv ℝ (ψ : ℂ → ℝ) (I x) a := by
    change fderiv ℝ ((ψ : ℂ → ℝ) ∘ I) x (I.symm a) = _
    have h : fderiv ℝ ((ψ : ℂ → ℝ) ∘ I) x =
        (fderiv ℝ (ψ : ℂ → ℝ) (I x)).comp I.toContinuousLinearEquiv.toContinuousLinearMap :=
      I.toContinuousLinearEquiv.comp_right_fderiv
    rw [h]
    simp
  have h := hw (I.symm a) η
  simp_rw [hD] at h
  change (∫ x in (U : Set Plane), f x * fderiv ℝ (ψ : ℂ → ℝ) (I x) a) =
    -(∫ x in (U : Set Plane), k x (I.symm a) * ψ (I x)) at h
  have hI : MeasurePreserving I.symm (volume : Measure ℂ) (volume : Measure Plane) :=
    I.symm.measurePreserving
  rw [← hI.setIntegral_preimage_emb I.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ f x * fderiv ℝ (ψ : ℂ → ℝ) (I x) a) (U : Set Plane),
    ← hI.setIntegral_preimage_emb I.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ k x (I.symm a) * ψ (I x)) (U : Set Plane)] at h
  simpa only [I.apply_symm_apply] using h

private theorem isometry_second_precomp
    (I : Plane ≃ₗᵢ[ℝ] ℂ) (f : Plane → ℂ) (x a : ℂ) :
    fderiv ℝ (fderiv ℝ (f ∘ I.symm)) x a =
      (fderiv ℝ (fderiv ℝ f) (I.symm x) (I.symm a)).comp
        I.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  let A := I.toContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ ℂ)
  have h : fderiv ℝ (f ∘ I.symm) = (A ∘ fderiv ℝ f) ∘ I.symm := by
    funext y
    exact I.symm.toContinuousLinearEquiv.comp_right_fderiv
  rw [h]
  change (fderiv ℝ ((A ∘ fderiv ℝ f) ∘ I.symm.toContinuousLinearEquiv) x) a = _
  rw [I.symm.toContinuousLinearEquiv.comp_right_fderiv, A.comp_fderiv]
  rfl

private theorem isometry_second_postcomp
    (I : Plane ≃ₗᵢ[ℝ] ℂ) (f : ℂ → Plane) (x a : ℂ) :
    fderiv ℝ (fderiv ℝ (I ∘ f)) x a =
      I.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x a) := by
  let A := (ContinuousLinearEquiv.refl ℝ ℂ).arrowCongr I.toContinuousLinearEquiv
  have h : fderiv ℝ (I ∘ f) = A ∘ fderiv ℝ f := by
    funext y
    rw [I.comp_fderiv]
    rfl
  rw [h, A.comp_fderiv]
  rfl

private theorem isometry_local_energy
    (I : Plane ≃ₗᵢ[ℝ] ℂ) (U : Set Plane) (v : Plane → ℝ) (G : Plane → Plane)
    (henergy : ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ U →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball c r ∩ {x | |v x| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |v x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ K * (m : ℝ)) :
    ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ I.symm ⁻¹' U →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖I (G (I.symm x))‖ ^ 2)
          (ball c r ∩ {x | |v (I.symm x)| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |v (I.symm x)| < (m : ℝ)},
          ‖I (G (I.symm x))‖ ^ 2) ≤ K * (m : ℝ) := by
  intro c r hr hclosed
  have hclosed' : closedBall (I.symm c) r ⊆ U := by
    intro x hx
    have hx' : I x ∈ closedBall c r := by
      rwa [← I.preimage_closedBall c r] at hx
    simpa only [mem_preimage, I.symm_apply_apply] using hclosed hx'
  obtain ⟨K, hK, hE⟩ := henergy (I.symm c) r hr hclosed'
  refine ⟨K, hK, ?_⟩
  intro m hm
  have hI : MeasurePreserving I.symm (volume : Measure ℂ) (volume : Measure Plane) :=
    I.symm.measurePreserving
  have hS : I.symm ⁻¹' (ball (I.symm c) r ∩ {x | |v x| < (m : ℝ)}) =
      ball c r ∩ {x | |v (I.symm x)| < (m : ℝ)} := by
    rw [preimage_inter, I.symm.preimage_ball, LinearIsometryEquiv.symm_symm, I.apply_symm_apply]
    rfl
  obtain ⟨hi, hb⟩ := hE m hm
  constructor
  · simpa only [Function.comp_def, I.norm_map, hS] using
      (hI.integrableOn_comp_preimage I.symm.toMeasurableEquiv.measurableEmbedding).mpr hi
  · simpa only [Function.comp_def, I.norm_map, hS] using
      (hI.setIntegral_preimage_emb I.symm.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ ‖G x‖ ^ 2) (ball (I.symm c) r ∩ {x | |v x| < (m : ℝ)})).trans_le hb

/-- Genuine mixed-model chart transport of L1 scalar and tensor weak data,
including the smooth scalar shift, local strict-sublevel energy, and the literal
three-term transformed tensor jet. -/
theorem weak_data_comp_plane_complex_chart :
  ∀ (e : OpenPartialHomeomorph Plane ℂ)
    (_he : ContDiffOn ℝ ∞ e e.source) (_hes : ContDiffOn ℝ ∞ e.symm e.target)
    (v : Plane → ℝ) (G : Plane → Plane)
    (C : Plane → Plane →L[ℝ] Plane) (H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane)
    (_hv : IntegrableOn v e.source volume) (_hG : IntegrableOn G e.source volume)
    (_hC : IntegrableOn C e.source volume) (_hH : IntegrableOn H e.source volume)
    (_hweakv : ∀ (q : Plane) (ψ : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ z in e.source, v z * fderiv ℝ (ψ : Plane → ℝ) z q) =
        -(∫ z in e.source, inner ℝ (G z) q * ψ z))
    (_hweakC : ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (q : Plane)
        (ψ : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ z in e.source, ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z q) =
        -(∫ z in e.source, ell (H z q) * ψ z))
    (_henergy : ∀ (c : Plane) (r : ℝ), 0 < r → closedBall c r ⊆ e.source →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun z ↦ ‖G z‖ ^ 2) (ball c r ∩ {z | |v z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |v z| < (m : ℝ)}, ‖G z‖ ^ 2) ≤ K * (m : ℝ))
    (σ : ℂ → ℝ) (_hσ : ContDiffOn ℝ ∞ σ e.target)
    (c : ℂ) (r : ℝ) (_hr : 0 < r) (_hclosed : closedBall c r ⊆ e.target),
    let D : TopologicalSpace.Opens ℂ := ⟨ball c r, isOpen_ball⟩
    let w : ℂ → ℝ := fun y ↦ v (e.symm y) + σ y
    let Gw : ℂ → ℂ := fun y ↦ (fderiv ℝ e.symm y).adjoint (G (e.symm y)) +
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ y)
    let P : ℂ → ℂ →L[ℝ] ℂ := fun y ↦
      (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y))
    ∃ J : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ,
      IntegrableOn w (D : Set ℂ) volume ∧ IntegrableOn Gw (D : Set ℂ) volume ∧
      IntegrableOn P (D : Set ℂ) volume ∧ IntegrableOn J (D : Set ℂ) volume ∧
      (∀ y ∈ (D : Set ℂ), ∀ q : ℂ,
        J y q =
          (fderiv ℝ (fderiv ℝ e) (e.symm y) (fderiv ℝ e.symm y q)).comp
            ((C (e.symm y)).comp (fderiv ℝ e.symm y)) +
          (fderiv ℝ e (e.symm y)).comp
            ((H (e.symm y) (fderiv ℝ e.symm y q)).comp (fderiv ℝ e.symm y)) +
          (fderiv ℝ e (e.symm y)).comp
            ((C (e.symm y)).comp (fderiv ℝ (fderiv ℝ e.symm) y q))) ∧
      (∀ (q : ℂ) (ψ : TestFunction D ℝ ⊤),
        (∫ y in (D : Set ℂ), w y * fderiv ℝ (ψ : ℂ → ℝ) y q) =
          -(∫ y in (D : Set ℂ), inner ℝ (Gw y) q * ψ y)) ∧
      (∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (q : ℂ) (ψ : TestFunction D ℝ ⊤),
        (∫ y in (D : Set ℂ), ell (P y) * fderiv ℝ (ψ : ℂ → ℝ) y q) =
          -(∫ y in (D : Set ℂ), ell (J y q) * ψ y)) ∧
      (∀ (d : ℂ) (ρ : ℝ), 0 < ρ → closedBall d ρ ⊆ (D : Set ℂ) →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
          IntegrableOn (fun y ↦ ‖Gw y‖ ^ 2)
            (ball d ρ ∩ {y | |w y| < (m : ℝ)}) volume ∧
          (∫ y in ball d ρ ∩ {y | |w y| < (m : ℝ)}, ‖Gw y‖ ^ 2) ≤ K * (m : ℝ)) := by
  intro e he hes v G C H hv hG hC hH hweakv hweakC henergy σ hσ c r hr hclosed
  dsimp only
  let I : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let d := I.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hds : d.source = I.symm ⁻¹' e.source := by
    simp [d]
  have hdt : d.target = e.target := by
    simp [d]
  have hd : ContDiffOn ℝ ∞ d d.source := by
    change ContDiffOn ℝ ∞ (e ∘ I.symm) d.source
    rw [hds]
    exact he.comp I.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hdi : ContDiffOn ℝ ∞ d.symm d.target := by
    change ContDiffOn ℝ ∞ (I ∘ e.symm) d.target
    rw [hdt]
    exact I.contDiff.comp_contDiffOn hes
  let u : ℂ → ℝ := fun x ↦ v (I.symm x)
  let V : ℂ → ℂ := fun x ↦ I (G (I.symm x))
  let Q := I.toContinuousLinearEquiv.arrowCongr I.toContinuousLinearEquiv
  let R := I.toContinuousLinearEquiv.arrowCongr Q
  let T : ℂ → ℂ →L[ℝ] ℂ := fun x ↦ Q (C (I.symm x))
  let S : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fun x ↦ R (H (I.symm x))
  have hI : MeasurePreserving I.symm (volume : Measure ℂ) (volume : Measure Plane) :=
    I.symm.measurePreserving
  have hu : IntegrableOn u d.source volume := by
    rw [hds]
    exact (hI.integrableOn_comp_preimage I.symm.toMeasurableEquiv.measurableEmbedding).mpr hv
  have hV : IntegrableOn V d.source volume := by
    rw [hds]
    exact I.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      ((hI.integrableOn_comp_preimage I.symm.toMeasurableEquiv.measurableEmbedding).mpr hG)
  have hT : IntegrableOn T d.source volume := by
    rw [hds]
    exact Q.toContinuousLinearMap.integrable_comp
      ((hI.integrableOn_comp_preimage I.symm.toMeasurableEquiv.measurableEmbedding).mpr hC)
  have hS : IntegrableOn S d.source volume := by
    rw [hds]
    exact R.toContinuousLinearMap.integrable_comp
      ((hI.integrableOn_comp_preimage I.symm.toMeasurableEquiv.measurableEmbedding).mpr hH)
  have hdsO : (⟨d.source, d.open_source⟩ : TopologicalSpace.Opens ℂ) =
      ⟨I.symm ⁻¹' e.source, e.open_source.preimage I.symm.continuous⟩ := by
    apply SetLike.coe_injective
    exact hds
  have hwu : ∀ (a : ℂ) (ψ : TestFunction ⟨d.source, d.open_source⟩ ℝ ⊤),
      (∫ x in d.source, u x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in d.source, inner ℝ (V x) a * ψ x) := by
    rw [hdsO, hds]
    intro a ψ
    have hw := isometry_weak_test I ⟨e.source, e.open_source⟩ v
      (fun x a ↦ inner ℝ (G x) a) hweakv a ψ
    convert hw using 1
    congr 1
    apply integral_congr_ae
    filter_upwards [] with x
    congr 1
    simpa only [V, I.apply_symm_apply] using I.inner_map_map (G (I.symm x)) (I.symm a)
  have hwT : ∀ (ell : (ℂ →L[ℝ] ℂ) →L[ℝ] ℝ) (a : ℂ)
      (ψ : TestFunction ⟨d.source, d.open_source⟩ ℝ ⊤),
      (∫ x in d.source, ell (T x) * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in d.source, ell (S x a) * ψ x) := by
    rw [hdsO, hds]
    intro ell a ψ
    exact isometry_weak_test I ⟨e.source, e.open_source⟩
      (fun x ↦ ell (Q (C x))) (fun x a ↦ ell (Q (H x a)))
      (hweakC (ell.comp Q.toContinuousLinearMap)) a ψ
  have hEu : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ d.source →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun x ↦ ‖V x‖ ^ 2) (ball c r ∩ {x | |u x| < (m : ℝ)}) volume ∧
        (∫ x in ball c r ∩ {x | |u x| < (m : ℝ)}, ‖V x‖ ^ 2) ≤ K * (m : ℝ) := by
    rw [hds]
    exact isometry_local_energy I e.source v G henergy
  obtain ⟨hww, hlocal⟩ := local_truncated_energy_comp_openPartialHomeomorph_l1
    d hd hdi u V hu hV hwu hEu σ (by rwa [hdt])
  let D : TopologicalSpace.Opens ℂ := ⟨ball c r, isOpen_ball⟩
  obtain ⟨hP, hJ, hwP⟩ := weak_derivative_conjugate_comp_chart d hd hdi T S hT hS hwT D
    (by change IsCompact (closure (ball c r)); rw [closure_ball c hr.ne']; exact isCompact_closedBall c r)
    (by change closure (ball c r) ⊆ d.target; rw [closure_ball c hr.ne', hdt]; exact hclosed)
  have hDe (x : ℂ) : fderiv ℝ d x =
      (fderiv ℝ e (I.symm x)).comp I.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    I.symm.toContinuousLinearEquiv.comp_right_fderiv
  have hDi (y : ℂ) : fderiv ℝ d.symm y =
      I.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ e.symm y) :=
    I.comp_fderiv
  have hDDe (x a : ℂ) : fderiv ℝ (fderiv ℝ d) x a =
      (fderiv ℝ (fderiv ℝ e) (I.symm x) (I.symm a)).comp
        I.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    isometry_second_precomp I e x a
  have hDDi (y a : ℂ) : fderiv ℝ (fderiv ℝ d.symm) y a =
      I.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ e.symm) y a) :=
    isometry_second_postcomp I e.symm y a
  have hucomp (y : ℂ) : u (d.symm y) = v (e.symm y) := by
    change v (I.symm (I (e.symm y))) = _
    rw [I.symm_apply_apply]
  have hVcomp (y : ℂ) : (fderiv ℝ d.symm y).adjoint (V (d.symm y)) =
      (fderiv ℝ e.symm y).adjoint (G (e.symm y)) := by
    rw [hDi, ContinuousLinearMap.adjoint_comp]
    change (fderiv ℝ e.symm y).adjoint
      (I.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
        (I (G (I.symm (I (e.symm y)))))) = _
    simp only [I.symm_apply_apply]
    rw [show I.toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      I.symm.toContinuousLinearEquiv.toContinuousLinearMap from I.adjoint_eq_symm]
    simp
  have hPeq (y : ℂ) : chartConjugateEndomorphism d T y =
      (fderiv ℝ e (e.symm y)).comp ((C (e.symm y)).comp (fderiv ℝ e.symm y)) := by
    rw [chartConjugateEndomorphism, hDe, hDi]
    ext a
    simp [d, T, Q, ContinuousLinearEquiv.arrowCongr_apply]
  refine ⟨chartConjugateDerivative d T S, ?_, ?_, ?_, hJ, ?_, ?_, ?_, ?_⟩
  · simpa only [TopologicalSpace.Opens.coe_mk, hucomp] using (hlocal c r hr (by rwa [hdt])).1
  · simpa only [TopologicalSpace.Opens.coe_mk, hucomp, hVcomp] using (hlocal c r hr (by rwa [hdt])).2.1
  · exact hP.congr (Eventually.of_forall hPeq)
  · intro y _hy a
    rw [chartConjugateDerivative_apply, hDDe, hDe, hDi, hDDi]
    ext b
    simp [d, T, S, R, Q, ContinuousLinearEquiv.arrowCongr_apply]
  · intro a ψ
    have hsub : D ≤ (⟨d.target, d.open_target⟩ : TopologicalSpace.Opens ℂ) := by
      change ball c r ⊆ d.target
      rw [hdt]
      exact ball_subset_closedBall.trans hclosed
    have hw := restrict_complex_weak_test hsub (fun a ψ ↦ (hww a ψ).2.2) a ψ
    simpa only [hucomp, hVcomp] using hw
  · intro ell a ψ
    simpa only [hPeq] using hwP ell a ψ
  · intro x ρ hρ hρD
    simpa only [hucomp, hVcomp] using
      (hlocal x ρ hρ (by rw [hdt]; exact hρD.trans (ball_subset_closedBall.trans hclosed))).2.2

end CriticalPoint
