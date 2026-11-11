module

public import CriticalPoint.Spectral.H1Completion
public import CriticalPoint.Geometry.RiemannianVolumePositive
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Partial
import CriticalPoint.Analysis.InjectiveDerivativeTransfer
import CriticalPoint.Analysis.JointC2FromParameterDerivative

/-!
# Joint regularity from native L² parameter jets

For smooth functions on a compact smooth Riemannian surface, native
original-volume L² C² dependence and identified first and second L² parameter
jets imply joint chart C² regularity, provided the spatial jets are jointly
continuous through orders two for the functions, one for their first parameter
jets, and zero for their second parameter jets. Every parameter direction also
has a smooth representative agreeing with both the native L² derivative and
the pointwise parameter derivative. No pointwise parameter differentiability
is assumed.

The native map `h1ToL2 g ∘ smoothToH1 g` agrees with `ContinuousMap.toLp` on
smooth functions. Full support of the same Riemannian volume makes this map
injective on continuous functions. Chart continuity and compactness give
continuous candidate derivatives in `C(M, ℝ)`, reconstructed as finite sums over
the Euclidean basis. `hasFDerivAt_of_injective_comp`, using the Banach fundamental
theorem of calculus and integral transport, lifts the native derivatives first
for the functions and then for their first jets. Continuous evaluation gives
actual pointwise parameter derivatives. Joint first-derivative calculus makes
the first jets jointly C¹, and `contDiffOn_two_of_parameter_derivative` proves
joint C² by deriving the mixed partial identities. The smooth representative
in direction `a` is the finite sum `∑ i, a i • V t i`.

This is the calculus step in the parametric elliptic regularity argument
supporting Uhlenbeck (1976), pp. 1063–1064 and 1075–1076, used for the generic
metric assertion on p. 2 of Gu–Yau, `critical-points.pdf`. The elliptic consumer
must establish the spatial-jet continuity hypotheses separately. All native
Sobolev maps and the volume use the given smooth metric `g`.
-/

public section
open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

private abbrev Parameter (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def coordinateSum {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin n → F) : Parameter n →L[ℝ] F :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).smulRight (v i)

private theorem coordinateSum_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Fin n → F) (a : Parameter n) :
    coordinateSum v a = ∑ i, a i • v i := by
  simp [coordinateSum, PiLp.proj_apply]

private theorem coordinateSum_basis {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Parameter n →L[ℝ] F) :
    coordinateSum (fun i ↦ L (EuclideanSpace.single i 1)) = L := by
  ext a
  rw [coordinateSum_apply]
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] using
    congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr a)

private theorem coordinateSum_map {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : F →L[ℝ] G) (v : Fin n → F) :
    coordinateSum (fun i ↦ J (v i)) = J.comp (coordinateSum v) := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [coordinateSum_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]

private theorem coordinateSum_continuousOn {n : ℕ} {F X : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    {s : Set X} {v : X → Fin n → F} (hv : ∀ i, ContinuousOn (fun x ↦ v x i) s) :
    ContinuousOn (fun x ↦ coordinateSum (v x)) s := by
  apply continuousOn_finsetSum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (Parameter n) F
    (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i)).continuous.comp_continuousOn (hv i)

private theorem coordinateSum_contDiffOn {n : ℕ} {F X : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {v : X → Fin n → F} (hv : ∀ i, ContDiffOn ℝ 1 (fun x ↦ v x i) s) :
    ContDiffOn ℝ 1 (fun x ↦ coordinateSum (v x)) s := by
  apply ContDiffOn.sum
  intro i _
  exact (hv i).continuousLinearMap_comp
    (ContinuousLinearMap.smulRightL ℝ (Parameter n) F
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i))

private theorem jointC1 {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set P} {S : Set E} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (f : P → E → F) (A : P → E → P →L[ℝ] F) (B : P → E → E →L[ℝ] F)
    (hA : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (fun s ↦ f s x) (A t x) t)
    (hB : ∀ t ∈ Ω, ∀ x ∈ S, HasFDerivAt (f t) (B t x) x)
    (cA : ContinuousOn (Function.uncurry A) (Ω ×ˢ S))
    (cB : ContinuousOn (Function.uncurry B) (Ω ×ˢ S)) :
    ContDiffOn ℝ 1 (Function.uncurry f) (Ω ×ˢ S) := by
  have hopen := hΩ.prod hS
  have hd (q : P × E) (hq : q ∈ Ω ×ˢ S) :
      HasFDerivAt (Function.uncurry f) ((A q.1 q.2).coprod (B q.1 q.2)) q := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod
    · filter_upwards [hopen.mem_nhds hq] with z hz
      exact hA z.1 hz.1 z.2 hz.2
    · filter_upwards [hopen.mem_nhds hq] with z hz
      exact hB z.1 hz.1 z.2 hz.2
    · exact cA.continuousAt (hopen.mem_nhds hq)
    · exact cB.continuousAt (hopen.mem_nhds hq)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hopen.uniqueDiffOn]
  exact ⟨by simp, _, contDiffOn_zero.mpr (cA.continuousLinearMapCoprod cB),
    fun q hq ↦ (hd q hq).hasFDerivWithinAt⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def smoothContinuous (u : C^∞⟮model, M; ℝ⟯) : C(M, ℝ) :=
  ⟨u, u.contMDiff.continuous⟩

private theorem smoothContinuous_toLp (g : SmoothMetric M) (u : C^∞⟮model, M; ℝ⟯) :
    ContinuousMap.toLp 2 (riemannianVolume g) ℝ (smoothContinuous u) =
      h1ToL2 g (smoothToH1 g u) := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (riemannianVolume g) (smoothContinuous u)).trans
    (h1ToL2_coeFn g u).symm

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem continuousOn_of_chart {P : Type*} [TopologicalSpace P]
    {Ω : Set P} (hΩ : IsOpen Ω) (f : P → M → ℝ)
    (hf : ∀ p : M, ContinuousOn
      (fun q : P × Plane ↦ f q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target)) :
    ContinuousOn (Function.uncurry f) (Ω ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  have hC := (hf x).continuousAt (x := (t, extChartAt model x x))
    ((hΩ.prod (isOpen_extChartAt_target (I := model) x)).mem_nhds
      ⟨ht, mem_extChartAt_target (I := model) x⟩)
  have hT : ContinuousAt (fun q : P × M ↦ (q.1, extChartAt model x q.2)) (t, x) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := model) x).comp continuousAt_snd)
  have hcomp := hC.comp (f := fun q : P × M ↦ (q.1, extChartAt model x q.2)) hT
  apply (hcomp.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := model) x)] with q hq
  exact congrArg (f q.1) ((extChartAt model x).left_inv hq).symm

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem continuousOn_smoothContinuous {P : Type*} [TopologicalSpace P]
    {Ω : Set P} (hΩ : IsOpen Ω) (f : P → C^∞⟮model, M; ℝ⟯)
    (hf : ∀ p : M, ContinuousOn
      (fun q : P × Plane ↦ f q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target)) :
    ContinuousOn (fun t ↦ smoothContinuous (f t)) Ω :=
  ContinuousMap.continuousOn_of_continuousOn_uncurry _ (continuousOn_of_chart hΩ _ hf)

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem chart_values_continuous {P : Type*} [TopologicalSpace P]
    {Ω : Set P} (f : P → C^∞⟮model, M; ℝ⟯) (p : M)
    (hf : ContinuousOn
      (fun q : P × Plane ↦ iteratedFDeriv ℝ 0
        ((f q.1 : M → ℝ) ∘ (extChartAt model p).symm) q.2)
      (Ω ×ˢ (extChartAt model p).target)) :
    ContinuousOn (fun q : P × Plane ↦ f q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target) := by
  simpa only [Function.comp_def, continuousMultilinearCurryFin0_apply,
    iteratedFDeriv_zero_apply] using
    (continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.comp_continuousOn hf

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] in
private theorem chart_fderiv_continuous {P : Type*} [TopologicalSpace P]
    {Ω : Set P} (f : P → C^∞⟮model, M; ℝ⟯) (p : M)
    (hf : ContinuousOn
      (fun q : P × Plane ↦ iteratedFDeriv ℝ 1
        ((f q.1 : M → ℝ) ∘ (extChartAt model p).symm) q.2)
      (Ω ×ˢ (extChartAt model p).target)) :
    ContinuousOn (fun q : P × Plane ↦
      fderiv ℝ ((f q.1 : M → ℝ) ∘ (extChartAt model p).symm) q.2)
      (Ω ×ˢ (extChartAt model p).target) := by
  apply ((continuousMultilinearCurryFin1 ℝ Plane ℝ).continuous.comp_continuousOn hf).congr
  intro q _
  ext a
  simp

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chart_smooth (u : C^∞⟮model, M; ℝ⟯) (p : M) :
    ContDiffOn ℝ ∞ ((u : M → ℝ) ∘ (extChartAt model p).symm)
      (extChartAt model p).target :=
  (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := model) p)).contDiffOn

private theorem native_derivative_lift {n : ℕ} (g : SmoothMetric M)
    (Ω : Set (Parameter n)) (U : Parameter n → C^∞⟮model, M; ℝ⟯)
    (V : Parameter n → Fin n → C^∞⟮model, M; ℝ⟯)
    (hΩ : IsOpen Ω)
    (hU : ∀ t ∈ Ω, DifferentiableAt ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t)
    (hV : ∀ t ∈ Ω, ∀ i, h1ToL2 g (smoothToH1 g (V t i)) =
      fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t (EuclideanSpace.single i 1))
    (cV : ∀ p i, ContinuousOn
      (fun q : Parameter n × Plane ↦ V q.1 i ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target)) :
    ∀ t ∈ Ω, HasFDerivAt (fun s ↦ smoothContinuous (U s))
      (coordinateSum (fun i ↦ smoothContinuous (V t i))) t := by
  let J := ContinuousMap.toLp 2 (riemannianVolume g) ℝ (E := ℝ)
  have cA : ContinuousOn
      (fun t ↦ coordinateSum (fun i ↦ smoothContinuous (V t i))) Ω :=
    coordinateSum_continuousOn (fun i ↦ continuousOn_smoothContinuous hΩ _ (fun p ↦ cV p i))
  apply hasFDerivAt_of_injective_comp J
    (ContinuousMap.toLp_injective (riemannianVolume g)) Ω _ _ hΩ cA
  intro t ht
  have hmap : J.comp (coordinateSum (fun i ↦ smoothContinuous (V t i))) =
      fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t := by
    rw [← coordinateSum_basis (fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t)]
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, coordinateSum_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show J (smoothContinuous (V t i)) = h1ToL2 g (smoothToH1 g (V t i)) from
      smoothContinuous_toLp g (V t i), hV t ht i]
  rw [hmap]
  simpa only [J, smoothContinuous_toLp] using (hU t ht).hasFDerivAt

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem pointwise_derivative {n : ℕ}
    {U : Parameter n → C^∞⟮model, M; ℝ⟯}
    {V : Parameter n → Fin n → C^∞⟮model, M; ℝ⟯} {t : Parameter n}
    (hd : HasFDerivAt (fun s ↦ smoothContinuous (U s))
      (coordinateSum (fun i ↦ smoothContinuous (V t i))) t) (x : M) :
    HasFDerivAt (fun s ↦ U s x) (coordinateSum (fun i ↦ V t i x)) t := by
  have hx := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp t hd
  rw [← coordinateSum_map] at hx
  exact hx

/-- Recover joint chart C² regularity and smooth representatives of every
parameter derivative from native L² derivative identities and continuous
spatial jets. All Sobolev maps use the original metric and its volume. -/
theorem contDiffOn_of_L2_parameter_jets (g : SmoothMetric M) (n : ℕ) :
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯)
    (V : EuclideanSpace ℝ (Fin n) → Fin n → C^∞⟮model, M; ℝ⟯)
    (W : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → C^∞⟮model, M; ℝ⟯),
    IsOpen Ω →
    ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω →
    (∀ t ∈ Ω, ∀ i, h1ToL2 g (smoothToH1 g (V t i)) =
      fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t (EuclideanSpace.single i 1)) →
    (∀ t ∈ Ω, ∀ i j, h1ToL2 g (smoothToH1 g (W t i j)) =
      fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ h1ToL2 g (smoothToH1 g (U q)))
        s (EuclideanSpace.single i 1)) t (EuclideanSpace.single j 1)) →
    (∀ (p : M), ∀ k ≤ 2, ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦
        iteratedFDeriv ℝ k ((U q.1 : M → ℝ) ∘ (extChartAt model p).symm) q.2)
      (Ω ×ˢ (extChartAt model p).target)) →
    (∀ (p : M) (i : Fin n), ∀ k ≤ 1, ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦
        iteratedFDeriv ℝ k ((V q.1 i : M → ℝ) ∘ (extChartAt model p).symm) q.2)
      (Ω ×ˢ (extChartAt model p).target)) →
    (∀ (p : M) (i j : Fin n), ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ W q.1 i j ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target)) →
    (∀ p : M, ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ U q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target)) ∧
    ∀ t ∈ Ω, ∀ a : EuclideanSpace ℝ (Fin n), ∃ D : C^∞⟮model, M; ℝ⟯,
      h1ToL2 g (smoothToH1 g D) =
        fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t a ∧
      ∀ x, fderiv ℝ (fun s ↦ U s x) t a = D x := by
  intro Ω U V W hΩ hU hV hW cU cV cW
  have cV0 (p : M) (i : Fin n) :=
    chart_values_continuous (fun t ↦ V t i) p (cV p i 0 (by omega))
  have hDU := native_derivative_lift g Ω U V hΩ
    (fun t ht ↦ (hU.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)) hV cV0
  have cL2V (i : Fin n) :
      ContDiffOn ℝ 1 (fun t ↦ h1ToL2 g (smoothToH1 g (V t i))) Ω := by
    have hc := (hU.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const (c := EuclideanSpace.single i 1))
    exact hc.congr (fun t ht ↦ hV t ht i)
  have dL2V (t : Parameter n) (ht : t ∈ Ω) (i : Fin n) :
      fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (V s i))) t =
        fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ h1ToL2 g (smoothToH1 g (U q)))
          s (EuclideanSpace.single i 1)) t := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hΩ.mem_nhds ht] with s hs
    exact hV s hs i
  have hDV (i : Fin n) := native_derivative_lift g Ω (fun t ↦ V t i)
    (fun t j ↦ W t i j) hΩ
    (fun t ht ↦ ((cL2V i).contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num))
    (fun t ht j ↦ by rw [dL2V t ht i]; exact hW t ht i j)
    (fun p j ↦ cW p i j)
  have jointV (p : M) (i : Fin n) : ContDiffOn ℝ 1
      (fun q : Parameter n × Plane ↦ V q.1 i ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target) := by
    apply jointC1 hΩ (isOpen_extChartAt_target (I := model) p)
      (fun t x ↦ V t i ((extChartAt model p).symm x))
      (fun t x ↦ coordinateSum (fun j ↦ W t i j ((extChartAt model p).symm x)))
      (fun t x ↦ fderiv ℝ ((V t i : M → ℝ) ∘ (extChartAt model p).symm) x)
    · intro t ht x _
      exact pointwise_derivative (U := fun s ↦ V s i) (V := fun s j ↦ W s i j)
        (hDV i t ht) _
    · intro t _ x hx
      exact ((chart_smooth (V t i) p).contDiffAt
        ((isOpen_extChartAt_target (I := model) p).mem_nhds hx)).differentiableAt
          (by simp) |>.hasFDerivAt
    · exact coordinateSum_continuousOn (fun j ↦ cW p i j)
    · exact chart_fderiv_continuous (fun t ↦ V t i) p (cV p i 1 le_rfl)
  constructor
  · intro p
    apply contDiffOn_two_of_parameter_derivative Ω (extChartAt model p).target
      (fun t x ↦ U t ((extChartAt model p).symm x))
      (fun t x ↦ coordinateSum (fun i ↦ V t i ((extChartAt model p).symm x)))
      hΩ (isOpen_extChartAt_target (I := model) p)
    · intro t ht x _
      exact pointwise_derivative (hDU t ht) _
    · intro t _
      exact (chart_smooth (U t) p).of_le (by simp)
    · exact cU p
    · exact coordinateSum_contDiffOn (jointV p)
  · intro t ht a
    refine ⟨∑ i, a i • V t i, ?_, ?_⟩
    · have heq : h1ToL2 g (smoothToH1 g (∑ i, a i • V t i)) =
          coordinateSum (fun i ↦ h1ToL2 g (smoothToH1 g (V t i))) a := by
        simp only [map_sum, map_smul, coordinateSum_apply]
      rw [heq]
      simp_rw [hV t ht]
      rw [coordinateSum_basis]
    · intro x
      rw [(pointwise_derivative (hDU t ht) x).fderiv, coordinateSum_apply]
      change _ = (ContMDiffMap.coeFnAddMonoidHom (∑ i, a i • V t i)) x
      rw [map_sum]
      simp

end CriticalPoint
