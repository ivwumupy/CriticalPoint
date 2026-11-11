module

public import CriticalPoint.Analysis.TracefreeMassChartLocality
public import CriticalPoint.Geometry.TracefreeSupportedExtension
import CriticalPoint.Spectral.TracefreeH1MassInjectivity
import CriticalPoint.Analysis.TracefreeChartRaw
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Smooth realization from local representatives of the native tracefree mass

On the original compact Hausdorff smooth Borel surface with smooth metric `g`,
`exists_tracefreeSmooth_of_local_mass_representatives` reconstructs a native
smooth, metric-self-adjoint, trace-zero tensor representing a given native H1
element. Its explicit premise supplies, around each point, a genuine smooth
cutoff supported in the canonical chart and equal to one on an open coordinate
patch, together with a smooth native tangent Hom field on the corresponding
surface patch. The field's canonical coordinates agree almost everywhere there
with the cutoff chart representative of the original completed mass.

A finite smooth partition of unity subordinate to these smaller surface patches
weights the local fields. Supported extension yields global smooth tracefree
pieces. For each piece, same-chart cutoff compatibility and the supplied local
almost-everywhere equality identify its chart mass with the corresponding
cutoff of the original mass. Both masses are fixed by the original chart
cutoff, so the single-chart mass norm bound identifies the completed masses.
Their finite sum recovers the original mass by the partition identity; native
H1 mass injectivity then identifies the original H1 element itself.

All tangent bundles, metric instances, Riemannian mass pairings, chart maps and
completions are the production constructions. The local representative premise
is the input to this reconstruction theorem; its derivation from elliptic
regularity belongs to the smooth-dual solution. This supplies the gluing step
in Gu–Yau, `critical-points.pdf`, Theorem 3.6, p. 11, after equation (3.4).
-/

public section

open Bundle MeasureTheory Set ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance gluingEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance gluingEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private lemma supported_piece_mass (g : SmoothMetric M) (p : M)
    (χ η : C^∞⟮model, M; ℝ⟯)
    (hχ : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (Ω : Set Plane)
    (hplateau : ∀ y ∈ Ω, χ ((extChartAt model p).symm y) = 1)
    (hη : tsupport (η : M → ℝ) ⊆
      (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' Ω)
    (F : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (a : TracefreeCompletion g .mass)
    (hrep : tracefreeMassChart g p χ hχ a =ᵐ[volume.restrict Ω]
      endomorphismCoordinate p F)
    (W : TracefreeSmooth g) (hW : ∀ x, W.1 x = η x • F x) :
    tracefreeMassMul g η a = tracefreeSmoothToCompletion g .mass W := by
  have hηs : tsupport (η : M → ℝ) ⊆ (extChartAt model p).source :=
    fun x hx ↦ (hη hx).1
  have habs : ∀ x, η x * χ x = η x := by
    intro x
    by_cases hx : x ∈ tsupport (η : M → ℝ)
    · have hxV := hη hx
      have hχx := hplateau ((extChartAt model p) x) hxV.2
      rw [(extChartAt model p).left_inv hxV.1] at hχx
      rw [hχx, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hcoord (y : Plane) : endomorphismCoordinate p W.1 y =
      η ((extChartAt model p).symm y) • endomorphismCoordinate p F y := by
    ext v
    simp only [endomorphismCoordinate_apply, hW, smul_apply, map_smul]
  have hchart : tracefreeMassChart g p χ hχ (tracefreeMassMul g η a) =
      tracefreeMassChart g p χ hχ (tracefreeSmoothToCompletion g .mass W) := by
    apply Lp.ext
    filter_upwards [tracefreeMassChart_massMul g p χ η hχ hηs a,
      tracefreeMassChart_smooth g p χ hχ W, ae_imp_of_ae_restrict hrep]
      with y hleft hright hlocal
    rw [hleft, hright]
    by_cases hy : y ∈ (extChartAt model p).target
    · have hscalar : chartScalarLocalization p η y = η ((extChartAt model p).symm y) := by
        unfold chartScalarLocalization
        exact Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩
      rw [hscalar, tracefreeMassChartRaw_on_target g p χ W hy, hcoord,
        smul_smul, mul_comm, habs]
      by_cases hyΩ : y ∈ Ω
      · rw [hlocal hyΩ]
      · have hηzero : η ((extChartAt model p).symm y) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hx
          have hxΩ := (hη hx).2
          exact hyΩ (by simpa only [mem_preimage, (extChartAt model p).right_inv hy] using hxΩ)
        rw [hηzero, zero_smul, zero_smul]
    · rw [tracefreeMassChartRaw_off_target g p χ W hy]
      have hscalar : chartScalarLocalization p η y = 0 := by
        unfold chartScalarLocalization
        exact Function.extend_apply' _ _ _ (by simpa using hy)
      rw [hscalar, zero_smul]
  have hχη : χ * η = η := by
    ext x
    exact (mul_comm (χ x) (η x)).trans (habs x)
  have hfixedA : tracefreeMassMul g χ (tracefreeMassMul g η a) =
      tracefreeMassMul g η a := by
    rw [← ContinuousLinearMap.comp_apply, ← tracefreeMassMul_mul, hχη]
  have hfixedW : tracefreeSmoothMul g χ W = W := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    rw [tracefreeSmoothMul_apply, hW, smul_smul, mul_comm, habs]
  obtain ⟨C, _, hbound⟩ := tracefreeMassMul_norm_le_chart g p χ hχ
  have hzero := hbound (tracefreeMassMul g η a - tracefreeSmoothToCompletion g .mass W)
  rw [map_sub, hfixedA, tracefreeMassMul_smooth, hfixedW,
    map_sub, hchart, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hzero
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (tracefreeMassMul g η a - tracefreeSmoothToCompletion g .mass W)]

/-- Genuine local smooth representatives of the canonical completed mass yield
an actual smooth tracefree tensor representing the original native H1 element. -/
theorem exists_tracefreeSmooth_of_local_mass_representatives (g : SmoothMetric M)
    (z : TracefreeH1 g)
    (hlocal : ∀ p : M, ∃ (χ : C^∞⟮model, M; ℝ⟯)
      (hχ : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
      (Ω : Set Plane),
      IsOpen Ω ∧ (extChartAt model p) p ∈ Ω ∧ Ω ⊆ (extChartAt model p).target ∧
      (∀ y ∈ Ω, χ ((extChartAt model p).symm y) = 1) ∧
      ∃ F : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
        ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
          (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) x (F x))
          ((extChartAt model p).source ∩ (extChartAt model p) ⁻¹' Ω) ∧
        (letI : RiemannianBundle (TangentSpace model : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
          ∀ x ∈ (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' Ω,
            (∀ v w, inner ℝ (F x v) w = inner ℝ v (F x w)) ∧
            LinearMap.trace ℝ (TangentSpace model x) (F x).toLinearMap = 0) ∧
        tracefreeMassChart g p χ hχ (tracefreeH1Mass g z) =ᵐ[volume.restrict Ω]
          endomorphismCoordinate p F) :
    ∃ U : TracefreeSmooth g, tracefreeSmoothToCompletion g .h1 U = z := by
  classical
  choose χ hχ Ω hΩ hpΩ hΩtarget hplateau F hF hSTF hrep using hlocal
  let V (p : M) := (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' Ω p
  have hV (p : M) : IsOpen (V p) :=
    (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := model) p) (hΩ p)
  have hpV (p : M) : p ∈ V p := ⟨mem_extChartAt_source p, hpΩ p⟩
  obtain ⟨ι, fs, hsub⟩ := SmoothBumpCovering.exists_isSubordinate model
    (s := (Set.univ : Set M)) (U := V) isClosed_univ
    (fun p _ ↦ (hV p).mem_nhds (hpV p))
  let : Fintype ι := fs.fintype
  let ρ := fs.toSmoothPartitionOfUnity
  have hρ (i : ι) : tsupport (ρ i : M → ℝ) ⊆ V (fs.c i) :=
    hsub.toSmoothPartitionOfUnity i
  have hext (i : ι) : ∃ W : TracefreeSmooth g, ∀ x, W.1 x = ρ i x • F (fs.c i) x :=
    exists_tracefreeSmooth_supported_extension g (V (fs.c i)) (hV (fs.c i))
      (ρ i) (hρ i) (F (fs.c i)) (hF (fs.c i)) (hSTF (fs.c i))
  choose W hW using hext
  have hmass (i : ι) : tracefreeSmoothToCompletion g .mass (W i) =
      tracefreeMassMul g (ρ i) (tracefreeH1Mass g z) :=
    (supported_piece_mass g (fs.c i) (χ (fs.c i)) (ρ i) (hχ (fs.c i))
      (Ω (fs.c i)) (hplateau (fs.c i)) (hρ i) (F (fs.c i))
      (tracefreeH1Mass g z) (hrep (fs.c i)) (W i) (hW i)).symm
  refine ⟨∑ i, W i, ?_⟩
  apply tracefreeH1Mass_injective g
  rw [tracefreeH1ToComponent_smooth, map_sum]
  simp only [hmass]
  apply tracefreeMassMul_partition g Finset.univ (fun i ↦ ρ i)
  intro x
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)

end CriticalPoint
