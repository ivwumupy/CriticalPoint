module

public import CriticalPoint.Geometry.ChartScalarExtension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith

/-!
# Finite chart cutoffs

For a finite set `S`, let `χ(p,r)` be the actual chart-zero-extension of
`z ↦ η(‖z - chartp p‖² / r²)`, where the real smooth bump has inner radius
`1/4` and outer radius `1`. The literal sum `Φ(r,x) = 1 - ∑p∈S χ(p,r,x)`
is globally C∞ for every sufficiently small positive radius. Each χ has
compact closed support inside its true chart source. Φ vanishes on a genuine
neighborhood of every marked point, has the uniform bound `|Φ| ≤ 1 + card S`,
and is eventually one at each fixed unmarked point as the radius tends to
zero through positive values. Empty finite sets are included.

The native bump and smooth squared norm give Euclidean regularity. Its closed
support lies in the radius-r coordinate closed ball. The actual chart-extension
theorem gives global smoothness, while continuity of the inverse chart and
Hausdorffness give compact, closed support in that ball's inverse image. For
each center choose a coordinate closed ball inside the true target and avoiding
the coordinate images of all other marked points that lie in its source. A
finite minimum supplies one positive radius. The own-center one germ and all
other-center zero germs give Φ's zero germ by a finite filter intersection.
Separate coordinate separation from any fixed unmarked point proves eventual
one there. The cardinality bound uses only `0 ≤ χ ≤ 1`, not disjoint supports.

The surface is only smooth and Hausdorff. No metric, measure, Borel structure,
compactness of the entire surface, eigenfunction, supplied separation, or
cutoff-regularity assumption occurs. Source role: the finite-puncture cutoff
step in Gu–Yau's weighted critical-point identity. This module does not assert
the global Stokes, residue, or weighted identity; those remain separate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private def fcLocal (η : ContDiffBump (0 : ℝ)) (c : Plane) (r : ℝ) : Plane → ℝ :=
  fun z ↦ η (‖z - c‖ ^ 2 / r ^ 2)

private lemma fcLocal_smooth (η : ContDiffBump (0 : ℝ)) (c : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (fcLocal η c r) := by
  exact η.contDiff.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2))

private lemma fcLocal_zero (η : ContDiffBump (0 : ℝ)) (hout : η.rOut = 1)
    (c : Plane) {r : ℝ} (hr : 0 < r) {z : Plane} (hz : r ≤ ‖z - c‖) :
    fcLocal η c r z = 0 := by
  apply η.zero_of_le_dist
  rw [hout, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (one_le_div (sq_pos_of_pos hr)).mpr ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hz)

private lemma fcLocal_support (η : ContDiffBump (0 : ℝ)) (hout : η.rOut = 1)
    (c : Plane) {r : ℝ} (hr : 0 < r) :
    tsupport (fcLocal η c r) ⊆ closedBall c r := by
  apply closure_minimal _ isClosed_closedBall
  apply Function.support_subset_iff'.mpr
  intro z hz
  exact fcLocal_zero η hout c hr (le_of_lt (by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hz))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private def fcChi (η : ContDiffBump (0 : ℝ)) (p : M) (r : ℝ) : M → ℝ :=
  chartScalarExtension p (fcLocal η (extChartAt model p p) r)

private lemma fcChi_abs_le_one (η : ContDiffBump (0 : ℝ)) (p x : M) (r : ℝ) :
    |fcChi η p r x| ≤ 1 := by
  classical
  by_cases hx : x ∈ (extChartAt model p).source
  · simp only [fcChi, chartScalarExtension, indicator_of_mem hx, Function.comp_apply, fcLocal]
    exact abs_le.mpr ⟨by linarith [η.nonneg (x := ‖extChartAt model p x -
      extChartAt model p p‖ ^ 2 / r ^ 2)], η.le_one⟩
  · simp only [fcChi, chartScalarExtension, indicator_of_notMem hx, abs_zero, zero_le_one]

private lemma fcChi_eventually_one (η : ContDiffBump (0 : ℝ))
    (hin : η.rIn = (1 : ℝ) / 4) (p : M) (r : ℝ) :
    fcChi η p r =ᶠ[𝓝 p] 1 := by
  have hη : (η : ℝ → ℝ) =ᶠ[𝓝 0] 1 :=
    η.eventuallyEq_one_of_mem_ball (by simp [hin])
  have hρsmooth : ContDiff ℝ ∞
      (fun z : Plane ↦ ‖z - extChartAt model p p‖ ^ 2 / r ^ 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2)
  have hρ : Tendsto (fun z : Plane ↦ ‖z - extChartAt model p p‖ ^ 2 / r ^ 2)
      (𝓝 (extChartAt model p p)) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousAt, sub_self, norm_zero, zero_pow two_ne_zero, zero_div] using
      hρsmooth.continuous.continuousAt (x := extChartAt model p p)
  have heq := (hη.comp_tendsto hρ).comp_tendsto (continuousAt_extChartAt (I := model) p)
  filter_upwards [heq, extChartAt_source_mem_nhds (I := model) p] with x hx hxs
  change (extChartAt model p).source.indicator
    (fcLocal η (extChartAt model p p) r ∘ extChartAt model p) x = 1
  rw [indicator_of_mem hxs]
  exact hx

private lemma fcChi_eventually_zero_away (η : ContDiffBump (0 : ℝ))
    (hout : η.rOut = 1) (p x : M) (hxp : x ≠ p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, fcChi η p r x = 0 := by
  classical
  by_cases hx : x ∈ (extChartAt model p).source
  · have hcoord : extChartAt model p x ≠ extChartAt model p p :=
      fun h ↦ hxp ((extChartAt model p).injOn hx (mem_extChartAt_source p) h)
    have hnorm : 0 < ‖extChartAt model p x - extChartAt model p p‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hcoord)
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,
        r < ‖extChartAt model p x - extChartAt model p p‖ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hnorm)
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    filter_upwards [hsmall, hpos] with r hrs hr
    change (extChartAt model p).source.indicator
      (fcLocal η (extChartAt model p p) r ∘ extChartAt model p) x = 0
    rw [indicator_of_mem hx]
    exact fcLocal_zero η hout _ hr hrs.le
  · exact Eventually.of_forall (fun r ↦ by
      change (extChartAt model p).source.indicator
        (fcLocal η (extChartAt model p p) r ∘ extChartAt model p) x = 0
      exact indicator_of_notMem hx _)

variable [IsManifold model ∞ M] [T2Space M]

omit [IsManifold model ∞ M] [T2Space M] in
private lemma fc_small_ball (S : Finset M) (p : M) :
    ∃ δ > 0, closedBall (extChartAt model p p) δ ⊆ (extChartAt model p).target ∧
      ∀ q ∈ S, q ≠ p → q ∉ (extChartAt model p).symm ''
        closedBall (extChartAt model p p) δ := by
  classical
  let e := extChartAt model p
  let bad : Set Plane := e '' (((S : Set M) \ {p}) ∩ e.source)
  have hbad : bad.Finite := (S.finite_toSet.subset (by
    intro q hq
    exact hq.1.1)).image e
  have hc : e p ∉ bad := by
    rintro ⟨q, hq, heq⟩
    have hqp : q = p := e.injOn hq.2 (mem_extChartAt_source p) heq
    exact hq.1.2 (by simpa only [mem_singleton_iff] using hqp)
  have hN : e.target ∩ badᶜ ∈ 𝓝 (e p) :=
    ((isOpen_extChartAt_target (I := model) p).inter hbad.isClosed.isOpen_compl).mem_nhds
      ⟨mem_extChartAt_target p, hc⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  refine ⟨δ, hδ, fun z hz ↦ (hball hz).1, ?_⟩
  intro q hq hqp
  rintro ⟨z, hz, hzq⟩
  have hzt := (hball hz).1
  have hqs : q ∈ e.source := hzq ▸ e.map_target hzt
  have hqz : e q = z := by rw [← hzq, e.right_inv hzt]
  exact (hball hz).2 ⟨q, ⟨⟨hq, by simpa only [mem_singleton_iff] using hqp⟩, hqs⟩, hqz⟩

private lemma fcChi_properties (η : ContDiffBump (0 : ℝ)) (hout : η.rOut = 1)
    (p : M) {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (extChartAt model p p) r ⊆ (extChartAt model p).target) :
    (ContMDiff model 𝓘(ℝ, ℝ) ∞ (fcChi η p r) ∧
      HasCompactSupport (fcChi η p r) ∧
      tsupport (fcChi η p r) ⊆ (extChartAt model p).source) ∧
    tsupport (fcChi η p r) ⊆ (extChartAt model p).symm ''
      closedBall (extChartAt model p p) r := by
  have hsupport := fcLocal_support η hout (extChartAt model p p) hr
  have hcompact : HasCompactSupport (fcLocal η (extChartAt model p p) r) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupport
  refine ⟨contMDiff_hasCompactSupport_chartScalarExtension p _
    (fcLocal_smooth η _ r) hcompact (hsupport.trans htarget), ?_⟩
  let e := extChartAt model p
  let K : Set M := e.symm '' closedBall (e p) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono htarget)
  apply closure_minimal _ hK.isClosed
  apply Function.support_subset_iff'.mpr
  intro x hx
  by_cases hxs : x ∈ e.source
  · have hzero : fcLocal η (e p) r (e x) = 0 := by
      by_contra hne
      exact hx ⟨e x, hsupport (subset_tsupport _ hne), e.left_inv hxs⟩
    change e.source.indicator (fcLocal η (e p) r ∘ e) x = 0
    rw [indicator_of_mem hxs]
    exact hzero
  · exact indicator_of_notMem hxs _

private def fcPhi (S : Finset M) (η : ContDiffBump (0 : ℝ)) (r : ℝ) : M → ℝ :=
  fun x ↦ 1 - ∑ p ∈ S, fcChi η p r x

omit [IsManifold model ∞ M] [T2Space M] in
private lemma fcPhi_bound (S : Finset M) (η : ContDiffBump (0 : ℝ)) (r : ℝ) (x : M) :
    |fcPhi S η r x| ≤ 1 + (S.card : ℝ) := by
  change |1 - ∑ p ∈ S, fcChi η p r x| ≤ _
  calc
    |1 - ∑ p ∈ S, fcChi η p r x| ≤ |(1 : ℝ)| + |∑ p ∈ S, fcChi η p r x| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (1 : ℝ) 0 (∑ p ∈ S, fcChi η p r x)
    _ ≤ 1 + ∑ p ∈ S, |fcChi η p r x| := by
      simpa only [abs_one] using
        add_le_add (le_refl |(1 : ℝ)|) (Finset.abs_sum_le_sum_abs (fun p ↦ fcChi η p r x) S)
    _ ≤ 1 + ∑ _p ∈ S, (1 : ℝ) :=
      add_le_add (le_refl (1 : ℝ)) (Finset.sum_le_sum fun p _ ↦ fcChi_abs_le_one η p x r)
    _ = 1 + (S.card : ℝ) := by simp

omit [IsManifold model ∞ M] [T2Space M] in
private lemma fcPhi_eventually_one_away (S : Finset M) (η : ContDiffBump (0 : ℝ))
    (hout : η.rOut = 1) (x : M) (hx : x ∉ S) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, fcPhi S η r x = 1 := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ S, fcChi η p r x = 0 :=
    (Filter.eventually_all_finset S).mpr fun p hp ↦
      fcChi_eventually_zero_away η hout p x (fun hxp ↦ hx (hxp.symm ▸ hp))
  filter_upwards [h] with r hr
  change 1 - ∑ p ∈ S, fcChi η p r x = 1
  rw [Finset.sum_eq_zero (fun p hp ↦ hr p hp), sub_zero]

/-- The literal normalized radial chart cutoffs produce a globally smooth
finite-set cutoff for all sufficiently small positive radii. The cutoff is
zero on a true neighborhood of each marked point, bounded by one plus the
cardinality, and eventually identically one at every fixed unmarked point. -/
theorem exists_eventually_smooth_finiteChartCutoff
    (S : Finset M) (η : ContDiffBump (0 : ℝ))
    (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1) :
    let χ : M → ℝ → M → ℝ := fun p r ↦ chartScalarExtension p
      (fun z ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
    let Φ : ℝ → M → ℝ := fun r x ↦ 1 - ∑ p ∈ S, χ p r x
    ∃ δ > 0,
      (∀ r : ℝ, 0 < r → r < δ →
        (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ p r) ∧
          HasCompactSupport (χ p r) ∧ tsupport (χ p r) ⊆ (extChartAt model p).source) ∧
        ContMDiff model 𝓘(ℝ, ℝ) ∞ (Φ r) ∧
        (∀ p ∈ S, Φ r =ᶠ[𝓝 p] 0) ∧
        (∀ x : M, |Φ r x| ≤ 1 + (S.card : ℝ))) ∧
      (∀ x : M, x ∉ S → ∀ᶠ r : ℝ in 𝓝[>] 0, Φ r x = 1) := by
  classical
  change ∃ δ > 0,
    (∀ r : ℝ, 0 < r → r < δ →
      (∀ p ∈ S, ContMDiff model 𝓘(ℝ, ℝ) ∞ (fcChi η p r) ∧
        HasCompactSupport (fcChi η p r) ∧
          tsupport (fcChi η p r) ⊆ (extChartAt model p).source) ∧
      ContMDiff model 𝓘(ℝ, ℝ) ∞ (fcPhi S η r) ∧
      (∀ p ∈ S, fcPhi S η r =ᶠ[𝓝 p] 0) ∧
      (∀ x : M, |fcPhi S η r x| ≤ 1 + (S.card : ℝ))) ∧
    (∀ x : M, x ∉ S → ∀ᶠ r : ℝ in 𝓝[>] 0, fcPhi S η r x = 1)
  choose d hd htarget havoid using fc_small_ball S
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ p ∈ S, δ ≤ d p := by
    by_cases hS : S.Nonempty
    · exact ⟨S.inf' hS d, (Finset.lt_inf'_iff hS).mpr (fun p _ ↦ hd p),
        fun p hp ↦ Finset.inf'_le d hp⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ False.elim (hS ⟨p, hp⟩)⟩
  refine ⟨δ, hδ, ?_, fun x hx ↦ fcPhi_eventually_one_away S η hout x hx⟩
  intro r hr hrδ
  have hrad (p : M) (hp : p ∈ S) : r ≤ d p := hrδ.le.trans (hle p hp)
  have hprops (p : M) (hp : p ∈ S) :=
    fcChi_properties η hout p hr ((closedBall_subset_closedBall (hrad p hp)).trans (htarget p))
  refine ⟨fun p hp ↦ (hprops p hp).1, ?_, ?_, fun x ↦ fcPhi_bound S η r x⟩
  · exact contMDiff_const.sub (contMDiff_finsetSum fun p hp ↦ (hprops p hp).1.1)
  · intro p hp
    have hterm (q : M) (hq : q ∈ S) :
        fcChi η q r =ᶠ[𝓝 p] fun _ ↦ if q = p then (1 : ℝ) else 0 := by
      by_cases hqp : q = p
      · subst q
        filter_upwards [fcChi_eventually_one η hin p r] with x hx
        simpa using hx
      · have hnBig : p ∉ (extChartAt model q).symm ''
            closedBall (extChartAt model q q) (d q) := havoid q p hp (Ne.symm hqp)
        have hnSmall : p ∉ (extChartAt model q).symm ''
            closedBall (extChartAt model q q) r :=
          fun h ↦ hnBig (Set.image_mono (closedBall_subset_closedBall (hrad q hq)) h)
        have hnSupport : p ∉ tsupport (fcChi η q r) :=
          fun h ↦ hnSmall ((hprops q hq).2 h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnSupport] with x hx
        simpa [hqp] using hx
    have hall : ∀ᶠ x in 𝓝 p, ∀ q ∈ S, fcChi η q r x = if q = p then (1 : ℝ) else 0 :=
      (Filter.eventually_all_finset S).mpr hterm
    filter_upwards [hall] with x hx
    change 1 - ∑ q ∈ S, fcChi η q r x = 0
    rw [Finset.sum_congr rfl (fun q hq ↦ hx q hq)]
    simp [hp]


/-- Each literal chart cutoff is smooth for all sufficiently small positive
radii, equals one near its center, and equals zero near the other marked points.
Its absolute value is at most one, and it eventually vanishes at every fixed
point different from its center. The center need not belong to the finite set. -/
theorem eventually_smooth_individualChartCutoff
    (S : Finset M) (p : M) (η : ContDiffBump (0 : ℝ))
    (hin : η.rIn = (1 : ℝ) / 4) (hout : η.rOut = 1) :
    let χ : ℝ → M → ℝ := fun r ↦ chartScalarExtension p
      (fun z ↦ η (‖z - extChartAt model p p‖ ^ 2 / r ^ 2))
    (∀ᶠ r : ℝ in 𝓝[>] 0,
      ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ r) ∧
      HasCompactSupport (χ r) ∧
      tsupport (χ r) ⊆ (extChartAt model p).source ∧
      (∀ x : M, |χ r x| ≤ 1) ∧
      χ r =ᶠ[𝓝 p] 1 ∧
      ∀ q ∈ S, q ≠ p → χ r =ᶠ[𝓝 q] 0) ∧
    ∀ x : M, x ≠ p → ∀ᶠ r : ℝ in 𝓝[>] 0, χ r x = 0 := by
  change (∀ᶠ r : ℝ in 𝓝[>] 0,
      ContMDiff model 𝓘(ℝ, ℝ) ∞ (fcChi η p r) ∧
      HasCompactSupport (fcChi η p r) ∧
      tsupport (fcChi η p r) ⊆ (extChartAt model p).source ∧
      (∀ x : M, |fcChi η p r x| ≤ 1) ∧
      fcChi η p r =ᶠ[𝓝 p] 1 ∧
      ∀ q ∈ S, q ≠ p → fcChi η p r =ᶠ[𝓝 q] 0) ∧
    ∀ x : M, x ≠ p → ∀ᶠ r : ℝ in 𝓝[>] 0, fcChi η p r x = 0
  refine ⟨?_, fun x hx ↦ fcChi_eventually_zero_away η hout p x hx⟩
  obtain ⟨δ, hδ, htarget, havoid⟩ := fc_small_ball S p
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hprops := fcChi_properties η hout p hr.1
    ((closedBall_subset_closedBall hr.2.le).trans htarget)
  refine ⟨hprops.1.1, hprops.1.2.1, hprops.1.2.2,
    fun x ↦ fcChi_abs_le_one η p x r, fcChi_eventually_one η hin p r, ?_⟩
  intro q hq hqp
  have hnSupport : q ∉ tsupport (fcChi η p r) := by
    intro hqSupport
    exact havoid q hq hqp
      (Set.image_mono (closedBall_subset_closedBall hr.2.le) (hprops.2 hqSupport))
  exact notMem_tsupport_iff_eventuallyEq.mp hnSupport

end CriticalPoint
