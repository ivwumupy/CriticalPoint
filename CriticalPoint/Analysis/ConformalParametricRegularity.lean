module

public import CriticalPoint.Spectral.ConformalResolventDerivative
public import CriticalPoint.Analysis.SurfaceForcedRegularity
public import CriticalPoint.Analysis.H1ParameterWeakEquation
public import CriticalPoint.Analysis.SurfaceSystemC2Convergence
public import CriticalPoint.Analysis.L2JetParameterCalculus
import CriticalPoint.Analysis.ParametricJets
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Joint chart C² regularity of conformal eigenfamilies

For finitely many smooth conformal directions on an actual compact Hausdorff
smooth Borel surface, an eigenfamily with C² eigenvalues and C² native L²
classes is jointly C² on every parameter/chart product. The parameter set is
any open set; no simplicity, normalization, or positive eigenvalue is needed.
Every first parameter derivative has a smooth representative agreeing both
with its original-volume L² class and with the pointwise Fréchet derivative.

The conformal Laplacian law rewrites the eigen-equation in the original metric
with potential `b(t) = lam(t) * exp(2 * Phi(t))`. The native Riesz identity first
lifts the family to C² in H1. Freezing the conformal metric at each parameter
makes the relative potential spatially constant there. Differentiating the
native weak equation once and twice and applying forced elliptic regularity
then produces smooth representatives of both parameter derivatives. The exact
conformal H1 equivalence transports them back to the original H1 and L² spaces.

The eigenfunction, first derivatives, and second derivatives form one finite
triangular potential system. Its second row of derivatives includes both mixed
terms, including when the directions coincide. The coefficient derivatives
are sums of continuous scalar factors times jointly smooth spatial factors;
all spatial jets are therefore jointly continuous and locally uniformly bounded
on compact chart sets. `tendstoUniformlyOn_chart_twoJets_of_h1_system` upgrades
the native H1 continuity of this system to local uniform convergence of its
spatial jets through order two, hence to joint continuity of those jets.
Finally `contDiffOn_of_L2_parameter_jets` supplies the genuine parameter calculus,
joint C² regularity, and pointwise identification in every parameter direction.

All metric changes use the original smooth metrics and their exact Riemannian
bundle instances. The actual Levi-Civita Laplacian, native Sobolev completion,
Riemannian volume, and spatial chart maps are preserved throughout.
Source: the analytic regularity input to Uhlenbeck (1976), pp. 1063–1064 and
Theorem 8, pp. 1075–1076, cited by Gu–Yau, `critical-points.pdf`, p. 2.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private def conformalLinear (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] C(M, ℝ) :=
  ∑ i, (EuclideanSpace.proj i).smulRight
    (⟨φ i, (φ i).contMDiff.continuous⟩ : C(M, ℝ))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma conformalLinear_apply (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : EuclideanSpace ℝ (Fin n)) (x : M) :
    conformalLinear n φ t x = (∑ i, t i • φ i) x := by
  change _ = (ContMDiffMap.coeFnAddMonoidHom (∑ i, t i • φ i)) x
  rw [map_sum]
  simp [conformalLinear, ContMDiffMap.coeFnAddMonoidHom]

private def conformalDensity (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : EuclideanSpace ℝ (Fin n)) : C(M, ℝ) :=
  NormedSpace.exp ((2 : ℝ) • conformalLinear n φ t)

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma conformalDensity_apply (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : EuclideanSpace ℝ (Fin n)) (x : M) :
    conformalDensity n φ t x = Real.exp (2 * (∑ i, t i • φ i) x) := by
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (continuous_eval_const x) ((2 : ℝ) • conformalLinear n φ t)
  simpa only [conformalDensity, ContinuousMap.evalAlgHom_apply, Real.exp_eq_exp_ℝ,
    ContinuousMap.smul_apply, smul_eq_mul, conformalLinear_apply] using h

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma contDiff_conformalDensity (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯) :
    ContDiff ℝ ∞ (conformalDensity n φ) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : C(M, ℝ) → C(M, ℝ)) :=
    AnalyticOnNhd.contDiff (fun x _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) x)
  exact he.comp (((2 : ℝ) • conformalLinear n φ).contDiff)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem fixed_laplacian_of_conformal_eigen
    (g : SmoothMetric M) (Φ u : C^∞⟮model, M; ℝ⟯) (lam : ℝ)
    (heigen : letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      ∀ x, -laplacian u x = lam * u x) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ x, -laplacian u x = (lam * Real.exp (2 * Φ x)) * u x := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x
  have h := congrArg Neg.neg (laplacian_conformal g
    (expConformalMetric g Φ Φ.contMDiff 1) (fun y ↦ Real.exp (2 * 1 * Φ y))
    (expConformalFactor_contMDiff Φ Φ.contMDiff 1)
    (fun y ↦ Real.exp_pos _) (expConformalMetric_inner g Φ Φ.contMDiff 1)
    u u.contMDiff x)
  rw [heigen x] at h
  simp only [mul_one, ← mul_neg] at h
  have h' := congrArg (fun a : ℝ ↦ Real.exp (2 * Φ x) * a) h
  simp only [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at h'
  calc
    -laplacian u x = Real.exp (2 * Φ x) * (lam * u x) := by
      simpa only [mul_assoc] using h'.symm
    _ = (lam * Real.exp (2 * Φ x)) * u x := by ring

private theorem h1RieszSolution_smooth_potential (g : SmoothMetric M)
    (u : C^∞⟮model, M; ℝ⟯) (b : C(M, ℝ))
    (hpde : letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ x, -laplacian u x = b x * u x) :
    h1RieszSolution g (continuousL2Multiplier (riemannianVolume g) (1 + b)
      (h1ToL2 g (smoothToH1 g u))) = smoothToH1 g u := by
  apply h1ToL2_injective g
  change geometricResolvent g _ = h1ToL2 g (smoothToH1 g u)
  apply (geometricResolvent_eq_smooth_iff g _ u).mpr
  apply Lp.ext
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g) (1 + b)
    (h1ToL2 g (smoothToH1 g u)), h1ToL2_coeFn g u,
    h1ToL2_coeFn g (smoothOneSubLaplacian g u)] with x hm hu hs
  rw [hm, hu, hs]
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change (1 + b x) * u x = u x - laplacian u x
  have hx := hpde x
  linarith

/-- Native H1 parameter regularity follows from the supplied native L2
regularity and the actual conformal eigen-equation. -/
private theorem contDiffOn_h1_conformal_eigenfamily
    (g : SmoothMetric M) (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯)
    (hlam : ContDiffOn ℝ 2 lam Ω)
    (hU : ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω)
    (heigen : ∀ t ∈ Ω,
      let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      ∀ x, -laplacian (U t) x = lam t * U t x) :
    ContDiffOn ℝ 2 (fun t ↦ smoothToH1 g (U t)) Ω := by
  let b : EuclideanSpace ℝ (Fin n) → C(M, ℝ) := fun t ↦
    lam t • conformalDensity n φ t
  have hb : ContDiffOn ℝ 2 b Ω :=
    hlam.smul ((contDiff_conformalDensity n φ).of_le (by simp)).contDiffOn
  have hsource : ContDiffOn ℝ 2
      (fun t ↦ continuousL2Multiplier (riemannianVolume g) (1 + b t)
        (h1ToL2 g (smoothToH1 g (U t)))) Ω :=
    ((continuousL2MultiplierCLM (riemannianVolume g)).contDiff.comp_contDiffOn
      (contDiffOn_const.add hb)).clm_apply hU
  apply ((h1RieszSolution g).contDiff.comp_contDiffOn hsource).congr
  intro t ht
  apply (h1RieszSolution_smooth_potential g (U t) (b t) ?_).symm
  simpa only [b, ContinuousMap.smul_apply, smul_eq_mul, conformalDensity_apply] using
    fixed_laplacian_of_conformal_eigen g (∑ i, t i • φ i) (U t) (lam t) (heigen t ht)

private theorem multiplier_smooth (g : SmoothMetric M) (u d : C^∞⟮model, M; ℝ⟯) :
    continuousL2Multiplier (riemannianVolume g) ⟨d, d.contMDiff.continuous⟩
      (h1ToL2 g (smoothToH1 g u)) = h1ToL2 g (smoothToH1 g (d * u)) := by
  apply Lp.ext
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g)
    ⟨d, d.contMDiff.continuous⟩ (h1ToL2 g (smoothToH1 g u)),
    h1ToL2_coeFn g u, h1ToL2_coeFn g (d * u)] with x hm hu hdu
  rw [hm, hu, hdu]
  rfl

private theorem multiplier_const (g : SmoothMetric M) (c : ℝ)
    (u : Lp ℝ 2 (riemannianVolume g)) :
    continuousL2Multiplier (riemannianVolume g) (ContinuousMap.const M c) u = c • u := by
  apply Lp.ext
  filter_upwards [continuousL2Multiplier_ae (riemannianVolume g)
    (ContinuousMap.const M c) u, Lp.coeFn_smul c u] with x hm hs
  simp only [hm, hs, ContinuousMap.const_apply, Pi.smul_apply, smul_eq_mul]

private theorem smooth_h1_parameter_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SmoothMetric M) (U : E → C^∞⟮model, M; ℝ⟯) (b : E → C(M, ℝ))
    (t a : E) (lam : ℝ) (d : C^∞⟮model, M; ℝ⟯)
    (hU : DifferentiableAt ℝ (fun s ↦ smoothToH1 g (U s)) t)
    (hb : DifferentiableAt ℝ b t)
    (hbt : b t = ContinuousMap.const M lam)
    (hdb : fderiv ℝ b t a = (⟨d, d.contMDiff.continuous⟩ : C(M, ℝ)))
    (hpde : ∀ᶠ s in 𝓝 t,
      letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ x, -laplacian (U s) x = b s x * U s x) :
    ∃ D : C^∞⟮model, M; ℝ⟯,
      smoothToH1 g D = fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t a := by
  let J := h1ToL2 g
  let z : E → H1 g := fun s ↦ smoothToH1 g (U s)
  let w : H1 g := fderiv ℝ z t a
  let T := continuousL2MultiplierCLM (riemannianVolume g)
  have hm := T.hasFDerivAt.comp t ((hasFDerivAt_const (1 : C(M, ℝ)) t).add hb.hasFDerivAt)
  have hz := J.hasFDerivAt.comp t hU.hasFDerivAt
  have hR := (h1RieszSolution g).hasFDerivAt.comp t (hm.clm_apply hz)
  have heq : z =ᶠ[𝓝 t] fun s ↦ h1RieszSolution g (T (1 + b s) (J (z s))) := by
    filter_upwards [hpde] with s hs
    exact (h1RieszSolution_smooth_potential g (U s) (b s) hs).symm
  have hw := congrArg (fun L : E →L[ℝ] H1 g ↦ L a)
    ((hR.congr_of_eventuallyEq heq).unique hU.hasFDerivAt)
  have hw' : w = h1RieszSolution g
      ((1 + lam) • J w + h1ToL2 g (smoothToH1 g (d * U t))) := by
    have hconst : (1 : C(M, ℝ)) + b t = ContinuousMap.const M (1 + lam) := by
      rw [hbt]
      ext x
      rfl
    simpa only [ContinuousLinearMap.comp_apply, add_apply, Function.comp_apply, Pi.add_apply,
      ContinuousLinearMap.flip_apply, zero_apply, zero_add,
      T, continuousL2MultiplierCLM_apply, hconst, hdb, multiplier_const,
      multiplier_smooth, w, z, J] using hw.symm
  apply exists_smooth_representative_of_h1_weak_forced g w lam (d * U t)
  intro v
  rw [hw', h1RieszSolution_inner, inner_add_left, real_inner_smul_left]
  rw [← hw']

/-- A first parameter derivative has a genuine smooth representative in the
original H1 completion. Identifying its pointwise values as derivatives of
`U` remains a separate quantitative elliptic step. -/
private theorem exists_smooth_h1_parameter_derivative_conformal
    (g : SmoothMetric M) (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯)
    (hΩ : IsOpen Ω) (hlam : ContDiffOn ℝ 2 lam Ω)
    (hU : ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω)
    (heigen : ∀ t ∈ Ω,
      let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      ∀ x, -laplacian (U t) x = lam t * U t x)
    (t : EuclideanSpace ℝ (Fin n)) (ht : t ∈ Ω) (a : EuclideanSpace ℝ (Fin n)) :
    ∃ D : C^∞⟮model, M; ℝ⟯,
      smoothToH1 g D = fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t a ∧
      h1ToL2 g (smoothToH1 g D) =
        fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t a := by
  let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
  let h := expConformalMetric g Φ Φ.contMDiff 1
  obtain ⟨e, he⟩ := exists_conformalH1ContinuousLinearEquiv g
    (fun x ↦ Real.exp (2 * 1 * Φ x)) (expConformalFactor_contMDiff Φ Φ.contMDiff 1)
    (fun _ ↦ Real.exp_pos _)
  have hH1 := contDiffOn_h1_conformal_eigenfamily g n φ Ω lam U hlam hU heigen
  have hH1h : ContDiffOn ℝ 2 (fun s ↦ smoothToH1 h (U s)) Ω := by
    apply (e.symm.contDiff.comp_contDiffOn hH1).congr
    intro s _hs
    exact (e.symm_apply_eq.mpr (he (U s)).symm).symm
  let L := conformalLinear n φ
  let b : EuclideanSpace ℝ (Fin n) → C(M, ℝ) := fun s ↦
    lam s • NormedSpace.exp ((2 : ℝ) • (L s - L t))
  have hexp : ContDiff ℝ 2 (NormedSpace.exp : C(M, ℝ) → C(M, ℝ)) :=
    AnalyticOnNhd.contDiff (fun x _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) x)
  have hb : ContDiffOn ℝ 2 b Ω :=
    hlam.smul ((hexp.comp ((L.contDiff.sub contDiff_const).const_smul (2 : ℝ))).contDiffOn)
  have hbt : b t = ContinuousMap.const M (lam t) := by
    simp only [b, sub_self, smul_zero, NormedSpace.exp_zero]
    ext x
    simp
  let d : C^∞⟮model, M; ℝ⟯ :=
    (fderiv ℝ lam t a) • 1 + (2 * lam t) • (∑ i, a i • φ i)
  have hdb : fderiv ℝ b t a = (⟨d, d.contMDiff.continuous⟩ : C(M, ℝ)) := by
    have hLin := (L.hasFDerivAt.sub (hasFDerivAt_const (L t) t)).const_smul (2 : ℝ)
    have hExp := (hasFDerivAt_exp (𝕂 := ℝ)).comp t hLin
    have hMul := ((hlam.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.smul hExp
    have hd := congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ] C(M, ℝ) ↦ K a) hMul.fderiv
    change fderiv ℝ b t a = _ at hd
    rw [hd]
    ext x
    simp [d, L, conformalLinear_apply, Function.comp_apply]
    ring
  have hpde : ∀ᶠ s in 𝓝 t,
      letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      ∀ x, -laplacian (U s) x = b s x * U s x := by
    filter_upwards [hΩ.mem_nhds ht] with s hs
    let _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    intro x
    have hg := fixed_laplacian_of_conformal_eigen g (∑ i, s i • φ i)
      (U s) (lam s) (heigen s hs) x
    have hc := congrArg Neg.neg (laplacian_conformal g h
      (fun y ↦ Real.exp (2 * 1 * Φ y)) (expConformalFactor_contMDiff Φ Φ.contMDiff 1)
      (fun _ ↦ Real.exp_pos _) (expConformalMetric_inner g Φ Φ.contMDiff 1)
      (U s) (U s).contMDiff x)
    simp only [mul_one, ← mul_neg, hg] at hc
    have hbx : b s x = lam s * Real.exp (2 * ((∑ i, s i • φ i) x - Φ x)) := by
      have hex := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
        (continuous_eval_const x) ((2 : ℝ) • (L s - L t))
      simpa only [b, ContinuousMap.evalAlgHom_apply, Real.exp_eq_exp_ℝ,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
        L, conformalLinear_apply, Φ] using congrArg (fun r : ℝ ↦ lam s * r) hex
    rw [hc, hbx, mul_sub, Real.exp_sub]
    ring
  obtain ⟨D, hD⟩ := smooth_h1_parameter_derivative h U b t a (lam t) d
    ((hH1h.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num))
    ((hb.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)) hbt hdb hpde
  have heq : (fun s ↦ e (smoothToH1 h (U s))) = fun s ↦ smoothToH1 g (U s) :=
    funext fun s ↦ he (U s)
  have hder := e.toContinuousLinearMap.hasFDerivAt.comp t
    ((hH1h.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
  have hder' := congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ] H1 g ↦ K a) hder.fderiv
  change fderiv ℝ (fun s ↦ e (smoothToH1 h (U s))) t a = _ at hder'
  rw [heq] at hder'
  have hDg : smoothToH1 g D = fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t a := by
    rw [← he D]
    change e (smoothToH1 h D) = _
    rw [hD, hder']
    rfl
  refine ⟨D, hDg, ?_⟩
  have hJder := (h1ToL2 g).hasFDerivAt.comp t
    ((hH1.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
  rw [hDg]
  exact (congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ]
    Lp ℝ 2 (riemannianVolume g) ↦ K a) hJder.fderiv).symm


private theorem smooth_h1_second_parameter_derivative
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (g : SmoothMetric M) (O : Set P) (z : P → H1 g) (b : P → C(M, ℝ))
    (hO : IsOpen O) (hz : ContDiffOn ℝ 2 z O) (hb : ContDiffOn ℝ 2 b O)
    (hweak : ∀ s ∈ O, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (z s) (smoothToH1 g v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume g) (1 + b s)
          (h1ToL2 g (z s))) (h1ToL2 g (smoothToH1 g v)))
    (t : P) (ht : t ∈ O) (d e : P) (lam : ℝ)
    (u ud ue bd be bde : C^∞⟮model, M; ℝ⟯)
    (hu : z t = smoothToH1 g u)
    (hud : fderiv ℝ z t d = smoothToH1 g ud)
    (hue : fderiv ℝ z t e = smoothToH1 g ue)
    (hbt : b t = ContinuousMap.const M lam)
    (hbd : fderiv ℝ b t d = (⟨bd, bd.contMDiff.continuous⟩ : C(M, ℝ)))
    (hbe : fderiv ℝ b t e = (⟨be, be.contMDiff.continuous⟩ : C(M, ℝ)))
    (hbde : fderiv ℝ (fun s ↦ fderiv ℝ b s e) t d =
      (⟨bde, bde.contMDiff.continuous⟩ : C(M, ℝ))) :
    ∃ D : C^∞⟮model, M; ℝ⟯,
      smoothToH1 g D = fderiv ℝ (fun s ↦ fderiv ℝ z s e) t d := by
  apply exists_smooth_representative_of_h1_weak_forced g
    (fderiv ℝ (fun s ↦ fderiv ℝ z s e) t d) lam (bd * ue + be * ud + bde * u)
  intro v
  have h := (h1_weak_parameter_derivative_equations g P O z b hO hz hb hweak
    t ht d e v).2
  have hconst : (1 : C(M, ℝ)) + b t = ContinuousMap.const M (1 + lam) := by
    rw [hbt]
    ext x
    rfl
  rw [hconst, hbd, hbe, hbde, hu, hud, hue, multiplier_const,
    multiplier_smooth, multiplier_smooth, multiplier_smooth] at h
  simpa only [map_add, inner_add_left, real_inner_smul_left, add_assoc] using h

private theorem relativeCoefficient_fderiv
    {A P : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] A) (lam : P → ℝ) (t s e : P)
    (hlam : DifferentiableAt ℝ lam s) :
    fderiv ℝ (fun q ↦ lam q • NormedSpace.exp ((2 : ℝ) • (L q - L t))) s e =
      (fderiv ℝ lam s e) • NormedSpace.exp ((2 : ℝ) • (L s - L t)) +
        lam s • (NormedSpace.exp ((2 : ℝ) • (L s - L t)) * ((2 : ℝ) • L e)) := by
  have hLin := (L.hasFDerivAt.sub (hasFDerivAt_const (L t) s)).const_smul (2 : ℝ)
  have hExp := (hasFDerivAt_exp (𝕂 := ℝ)).comp s hLin
  have hMul := hlam.hasFDerivAt.smul hExp
  have hd := congrArg (fun K : P →L[ℝ] A ↦ K e) hMul.fderiv
  change fderiv ℝ (fun q ↦ lam q • NormedSpace.exp ((2 : ℝ) • (L q - L t))) s e = _ at hd
  rw [hd]
  simp [add_comm]


private theorem relativeCoefficient_second_fderiv
    {A P : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] A) (lam : P → ℝ) (t d e : P)
    (hlam : ContDiffAt ℝ 2 lam t) :
    fderiv ℝ (fun s ↦ fderiv ℝ
      (fun q ↦ lam q • NormedSpace.exp ((2 : ℝ) • (L q - L t))) s e) t d =
      (fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) • (1 : A) +
        (fderiv ℝ lam t e) • ((2 : ℝ) • L d) +
        (fderiv ℝ lam t d) • ((2 : ℝ) • L e) +
        lam t • (((2 : ℝ) • L d) * ((2 : ℝ) • L e)) := by
  let E : P → A := fun s ↦ NormedSpace.exp ((2 : ℝ) • (L s - L t))
  have hE : HasFDerivAt E ((2 : ℝ) • L) t := by
    have hLin := (L.hasFDerivAt.sub (hasFDerivAt_const (L t) t)).const_smul (2 : ℝ)
    have hExp := (hasFDerivAt_exp (𝕂 := ℝ)).comp t hLin
    convert hExp using 1 <;> first | rfl | (ext a; simp)
  have hle₁ : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ lam s e) t :=
    (hlam.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hle := hle₁.differentiableAt (by norm_num)
  have hf := (hle.hasFDerivAt.smul hE).add
    ((hlam.differentiableAt (by norm_num)).hasFDerivAt.smul
      (hE.mul_const ((2 : ℝ) • L e)))
  have heq : (fun s ↦ fderiv ℝ
      (fun q ↦ lam q • NormedSpace.exp ((2 : ℝ) • (L q - L t))) s e) =ᶠ[𝓝 t]
      (fun s ↦ (fderiv ℝ lam s e) • E s + lam s • (E s * ((2 : ℝ) • L e))) := by
    filter_upwards [hlam.eventually (by norm_num)] with s hs
    exact relativeCoefficient_fderiv L lam t s e (hs.differentiableAt (by norm_num))
  have hd := congrArg (fun K : P →L[ℝ] A ↦ K d)
    (hf.congr_of_eventuallyEq heq).fderiv
  simpa [E, Function.comp_def, mul_comm, add_comm, add_left_comm, add_assoc] using hd

private theorem second_fderiv_clm
    {P F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (f : P → F) (t d e : P) (hf : ContDiffAt ℝ 2 f t) :
    fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ T (f q)) s e) t d =
      T (fderiv ℝ (fun s ↦ fderiv ℝ f s e) t d) := by
  have heq : (fun s ↦ fderiv ℝ (fun q ↦ T (f q)) s e) =ᶠ[𝓝 t]
      (fun s ↦ T (fderiv ℝ f s e)) := by
    filter_upwards [hf.eventually (by norm_num)] with s hs
    exact congrArg (fun K : P →L[ℝ] G ↦ K e)
      (T.hasFDerivAt.comp s (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hfe : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ f s e) t :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hd := T.hasFDerivAt.comp t (hfe.differentiableAt (by norm_num)).hasFDerivAt
  exact congrArg (fun K : P →L[ℝ] G ↦ K d)
    (hd.congr_of_eventuallyEq heq).fderiv

/-- The second parameter derivative also has a smooth representative, in the
original H1 completion and original-volume L2. No pointwise derivative claim
is used in constructing it. -/
private theorem exists_smooth_h1_second_parameter_derivative_conformal
    (g : SmoothMetric M) (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯)
    (hΩ : IsOpen Ω) (hlam : ContDiffOn ℝ 2 lam Ω)
    (hU : ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω)
    (heigen : ∀ t ∈ Ω,
      let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      ∀ x, -laplacian (U t) x = lam t * U t x)
    (t : EuclideanSpace ℝ (Fin n)) (ht : t ∈ Ω) (d e : EuclideanSpace ℝ (Fin n)) :
    ∃ D : C^∞⟮model, M; ℝ⟯,
      smoothToH1 g D =
        fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ smoothToH1 g (U q)) s e) t d ∧
      h1ToL2 g (smoothToH1 g D) =
        fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ h1ToL2 g (smoothToH1 g (U q))) s e) t d := by
  let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
  let h := expConformalMetric g Φ Φ.contMDiff 1
  obtain ⟨T, he⟩ := exists_conformalH1ContinuousLinearEquiv g
    (fun x ↦ Real.exp (2 * 1 * Φ x)) (expConformalFactor_contMDiff Φ Φ.contMDiff 1)
    (fun _ ↦ Real.exp_pos _)
  have hH1 := contDiffOn_h1_conformal_eigenfamily g n φ Ω lam U hlam hU heigen
  have hH1h : ContDiffOn ℝ 2 (fun s ↦ smoothToH1 h (U s)) Ω := by
    apply (T.symm.contDiff.comp_contDiffOn hH1).congr
    intro s _hs
    exact (T.symm_apply_eq.mpr (he (U s)).symm).symm
  let L := conformalLinear n φ
  let b : EuclideanSpace ℝ (Fin n) → C(M, ℝ) := fun s ↦
    lam s • NormedSpace.exp ((2 : ℝ) • (L s - L t))
  have hexp : ContDiff ℝ 2 (NormedSpace.exp : C(M, ℝ) → C(M, ℝ)) :=
    AnalyticOnNhd.contDiff (fun x _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) x)
  have hb : ContDiffOn ℝ 2 b Ω :=
    hlam.smul ((hexp.comp ((L.contDiff.sub contDiff_const).const_smul (2 : ℝ))).contDiffOn)
  have hbt : b t = ContinuousMap.const M (lam t) := by
    simp only [b, sub_self, smul_zero, NormedSpace.exp_zero]
    ext x
    simp
  let η (a : EuclideanSpace ℝ (Fin n)) : C^∞⟮model, M; ℝ⟯ := ∑ i, a i • φ i
  let b1 (a : EuclideanSpace ℝ (Fin n)) : C^∞⟮model, M; ℝ⟯ :=
    (fderiv ℝ lam t a) • 1 + (2 * lam t) • η a
  let b2 : C^∞⟮model, M; ℝ⟯ :=
    (fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) • 1 +
      (2 * fderiv ℝ lam t e) • η d + (2 * fderiv ℝ lam t d) • η e +
      (4 * lam t) • (η d * η e)
  have hdb (a : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ b t a = (⟨b1 a, (b1 a).contMDiff.continuous⟩ : C(M, ℝ)) := by
    have hd := relativeCoefficient_fderiv L lam t t a
      ((hlam.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num))
    change fderiv ℝ b t a = _ at hd
    rw [hd]
    ext x
    simp [b1, η, L, conformalLinear_apply]
    ring
  have hddb : fderiv ℝ (fun s ↦ fderiv ℝ b s e) t d =
      (⟨b2, b2.contMDiff.continuous⟩ : C(M, ℝ)) := by
    have hd := relativeCoefficient_second_fderiv L lam t d e
      (hlam.contDiffAt (hΩ.mem_nhds ht))
    change fderiv ℝ (fun s ↦ fderiv ℝ b s e) t d = _ at hd
    rw [hd]
    ext x
    simp [b2, η, L, conformalLinear_apply]
    ring
  have hpde : ∀ s ∈ Ω,
      letI _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      ∀ x, -laplacian (U s) x = b s x * U s x := by
    intro s hs
    let _metricH : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    intro x
    have hg := fixed_laplacian_of_conformal_eigen g (∑ i, s i • φ i)
      (U s) (lam s) (heigen s hs) x
    have hc := congrArg Neg.neg (laplacian_conformal g h
      (fun y ↦ Real.exp (2 * 1 * Φ y)) (expConformalFactor_contMDiff Φ Φ.contMDiff 1)
      (fun _ ↦ Real.exp_pos _) (expConformalMetric_inner g Φ Φ.contMDiff 1)
      (U s) (U s).contMDiff x)
    simp only [mul_one, ← mul_neg, hg] at hc
    have hbx : b s x = lam s * Real.exp (2 * ((∑ i, s i • φ i) x - Φ x)) := by
      have hex := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
        (continuous_eval_const x) ((2 : ℝ) • (L s - L t))
      simpa only [b, ContinuousMap.evalAlgHom_apply, Real.exp_eq_exp_ℝ,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
        L, conformalLinear_apply, Φ] using congrArg (fun r : ℝ ↦ lam s * r) hex
    rw [hc, hbx, mul_sub, Real.exp_sub]
    ring
  have hweak : ∀ s ∈ Ω, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 h (U s)) (smoothToH1 h v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume h) (1 + b s)
          (h1ToL2 h (smoothToH1 h (U s)))) (h1ToL2 h (smoothToH1 h v)) := by
    intro s hs v
    nth_rw 1 [← h1RieszSolution_smooth_potential h (U s) (b s) (hpde s hs)]
    exact h1RieszSolution_inner h _ _
  have hfirst (a : EuclideanSpace ℝ (Fin n)) :
      ∃ D : C^∞⟮model, M; ℝ⟯,
        smoothToH1 h D = fderiv ℝ (fun s ↦ smoothToH1 h (U s)) t a :=
    smooth_h1_parameter_derivative h U b t a (lam t) (b1 a)
      ((hH1h.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num))
      ((hb.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)) hbt (hdb a)
      (Filter.eventually_of_mem (hΩ.mem_nhds ht) (fun s hs ↦ hpde s hs))
  obtain ⟨Dd, hDd⟩ := hfirst d
  obtain ⟨De, hDe⟩ := hfirst e
  obtain ⟨D, hD⟩ := smooth_h1_second_parameter_derivative h Ω
    (fun s ↦ smoothToH1 h (U s)) b hΩ hH1h hb hweak t ht d e (lam t)
    (U t) Dd De (b1 d) (b1 e) b2 rfl hDd.symm hDe.symm hbt (hdb d) (hdb e) hddb
  have heq : (fun s ↦ T (smoothToH1 h (U s))) = fun s ↦ smoothToH1 g (U s) :=
    funext fun s ↦ he (U s)
  have hDg : smoothToH1 g D =
      fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ smoothToH1 g (U q)) s e) t d := by
    rw [← he D]
    change T (smoothToH1 h D) = _
    rw [hD, ← heq]
    exact (second_fderiv_clm T.toContinuousLinearMap
      (fun s ↦ smoothToH1 h (U s)) t d e
      (hH1h.contDiffAt (hΩ.mem_nhds ht))).symm
  refine ⟨D, hDg, ?_⟩
  rw [hDg]
  exact (second_fderiv_clm (h1ToL2 g) (fun s ↦ smoothToH1 g (U s)) t d e
    (hH1.contDiffAt (hΩ.mem_nhds ht))).symm

/-- Choose the finite smooth representative families used in the triangular
elliptic system. Their native H1 regularity is inherited from the original
C2 lift; pointwise parameter calculus is not asserted here. -/
private theorem exists_native_h1_twoJet_families_conformal
    (g : SmoothMetric M) (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯)
    (hΩ : IsOpen Ω) (hlam : ContDiffOn ℝ 2 lam Ω)
    (hU : ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω)
    (heigen : ∀ t ∈ Ω,
      let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      ∀ x, -laplacian (U t) x = lam t * U t x)
    : ∃ (V : EuclideanSpace ℝ (Fin n) → Fin n → C^∞⟮model, M; ℝ⟯)
        (W : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → C^∞⟮model, M; ℝ⟯),
      (∀ t ∈ Ω, ∀ i,
        smoothToH1 g (V t i) = fderiv ℝ (fun s ↦ smoothToH1 g (U s))
          t (EuclideanSpace.single i 1) ∧
        h1ToL2 g (smoothToH1 g (V t i)) = fderiv ℝ
          (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t (EuclideanSpace.single i 1)) ∧
      (∀ t ∈ Ω, ∀ i j,
        smoothToH1 g (W t i j) = fderiv ℝ
          (fun s ↦ fderiv ℝ (fun q ↦ smoothToH1 g (U q)) s (EuclideanSpace.single i 1))
          t (EuclideanSpace.single j 1) ∧
        h1ToL2 g (smoothToH1 g (W t i j)) = fderiv ℝ
          (fun s ↦ fderiv ℝ (fun q ↦ h1ToL2 g (smoothToH1 g (U q)))
            s (EuclideanSpace.single i 1)) t (EuclideanSpace.single j 1)) ∧
      (∀ i, ContDiffOn ℝ 1 (fun t ↦ smoothToH1 g (V t i)) Ω) ∧
      (∀ i j, ContinuousOn (fun t ↦ smoothToH1 g (W t i j)) Ω) := by
  classical
  have hv : ∀ (t : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      ∃ D : C^∞⟮model, M; ℝ⟯, t ∈ Ω →
        smoothToH1 g D = fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t (EuclideanSpace.single i 1) ∧
        h1ToL2 g (smoothToH1 g D) = fderiv ℝ
          (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t (EuclideanSpace.single i 1) := by
    intro t i
    by_cases ht : t ∈ Ω
    · obtain ⟨D, hD⟩ := exists_smooth_h1_parameter_derivative_conformal
        g n φ Ω lam U hΩ hlam hU heigen t ht (EuclideanSpace.single i 1)
      exact ⟨D, fun _ ↦ hD⟩
    · exact ⟨0, fun h ↦ (ht h).elim⟩
  choose V hV using hv
  have hw : ∀ (t : EuclideanSpace ℝ (Fin n)) (i j : Fin n),
      ∃ D : C^∞⟮model, M; ℝ⟯, t ∈ Ω →
        smoothToH1 g D = fderiv ℝ
          (fun s ↦ fderiv ℝ (fun q ↦ smoothToH1 g (U q)) s (EuclideanSpace.single i 1))
          t (EuclideanSpace.single j 1) ∧
        h1ToL2 g (smoothToH1 g D) = fderiv ℝ
          (fun s ↦ fderiv ℝ (fun q ↦ h1ToL2 g (smoothToH1 g (U q)))
            s (EuclideanSpace.single i 1)) t (EuclideanSpace.single j 1) := by
    intro t i j
    by_cases ht : t ∈ Ω
    · obtain ⟨D, hD⟩ := exists_smooth_h1_second_parameter_derivative_conformal
        g n φ Ω lam U hΩ hlam hU heigen t ht
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
      exact ⟨D, fun _ ↦ hD⟩
    · exact ⟨0, fun h ↦ (ht h).elim⟩
  choose W hW using hw
  refine ⟨V, W, (fun t ht i ↦ hV t i ht), (fun t ht i j ↦ hW t i j ht), ?_, ?_⟩
  · intro i
    have hz := contDiffOn_h1_conformal_eigenfamily g n φ Ω lam U hlam hU heigen
    have hd : ContDiffOn ℝ 1
        (fun t ↦ fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t (EuclideanSpace.single i 1)) Ω :=
      (hz.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
    exact hd.congr (fun t ht ↦ (hV t i ht).1)
  · intro i j
    have hz := contDiffOn_h1_conformal_eigenfamily g n φ Ω lam U hlam hU heigen
    have hd : ContDiffOn ℝ 1
        (fun t ↦ fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t (EuclideanSpace.single i 1)) Ω :=
      (hz.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
    have hdd := (hd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply
      (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ)))
    exact hdd.congr (fun t ht ↦ (hW t i j ht).1)

private abbrev Param (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def densitySmooth (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : Param n) : C^∞⟮model, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (2 * (∑ i, t i • φ i) x),
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (∑ i, t i • φ i).contMDiff)⟩

private def smoothContinuous (v : C^∞⟮model, M; ℝ⟯) : C(M, ℝ) :=
  ⟨v, v.contMDiff.continuous⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem smoothContinuous_density (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (t : Param n) : smoothContinuous (densitySmooth n φ t) = conformalDensity n φ t := by
  ext x
  exact (conformalDensity_apply n φ t x).symm

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_chart (v : C^∞⟮model, M; ℝ⟯) (p : M) :
    ContDiffOn ℝ ∞ ((v : M → ℝ) ∘ (extChartAt model p).symm)
      (extChartAt model p).target :=
  (v.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := model) p)).contDiffOn

private def ChartJetsContinuous {P : Type*} [TopologicalSpace P]
    (Ω : Set P) (A : P → C^∞⟮model, M; ℝ⟯) : Prop :=
  ∀ (p : M) (k : ℕ), ContinuousOn
    (fun q : P × Plane ↦ iteratedFDeriv ℝ k ((A q.1 : M → ℝ) ∘
      (extChartAt model p).symm) q.2) (Ω ×ˢ (extChartAt model p).target)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chartJetsContinuous_add {P : Type*} [TopologicalSpace P]
    {Ω : Set P} {A B : P → C^∞⟮model, M; ℝ⟯}
    (hA : ChartJetsContinuous Ω A) (hB : ChartJetsContinuous Ω B) :
    ChartJetsContinuous Ω (fun t ↦ A t + B t) := by
  intro p k
  apply ((hA p k).add (hB p k)).congr
  intro q hq
  exact iteratedFDeriv_add_apply
    (((smooth_chart (A q.1) p).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hq.2)).of_le (by simp))
    (((smooth_chart (B q.1) p).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hq.2)).of_le (by simp))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chartJetsContinuous_smul {P : Type*} [TopologicalSpace P]
    {Ω : Set P} {c : P → ℝ} {A : P → C^∞⟮model, M; ℝ⟯}
    (hc : ContinuousOn c Ω) (hA : ChartJetsContinuous Ω A) :
    ChartJetsContinuous Ω (fun t ↦ c t • A t) := by
  intro p k
  apply ((hc.comp continuousOn_fst (fun _ h ↦ h.1)).smul (hA p k)).congr
  intro q hq
  exact iteratedFDeriv_const_smul_apply' (a := c q.1)
    (((smooth_chart (A q.1) p).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hq.2)).of_le (by simp))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chartJetsContinuous_zero {P : Type*} [TopologicalSpace P] (Ω : Set P) :
    ChartJetsContinuous (M := M) Ω (fun _ ↦ 0) := by
  intro p k
  change ContinuousOn (fun q : P × Plane ↦ iteratedFDeriv ℝ k (0 : Plane → ℝ) q.2) _
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using
    (continuousOn_const : ContinuousOn (fun _ : P × Plane ↦ (0 : Plane [×k]→L[ℝ] ℝ))
      (Ω ×ˢ (extChartAt model p).target))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chartJetsContinuous_density_mul (n : ℕ)
    (φ : Fin n → C^∞⟮model, M; ℝ⟯) (v : C^∞⟮model, M; ℝ⟯) (Ω : Set (Param n)) :
    ChartJetsContinuous Ω (fun t ↦ densitySmooth n φ t * v) := by
  intro p k
  have hφ (i : Fin n) : ContDiffOn ℝ ∞
      (fun q : Param n × Plane ↦ φ i ((extChartAt model p).symm q.2))
      (univ ×ˢ (extChartAt model p).target) :=
    (smooth_chart (φ i) p).comp contDiffOn_snd (fun _ h ↦ h.2)
  have hs : ContDiffOn ℝ ∞
      (fun q : Param n × Plane ↦ ∑ i, q.1 i * φ i ((extChartAt model p).symm q.2))
      (univ ×ˢ (extChartAt model p).target) :=
    ContDiffOn.sum (fun i _ ↦
      ((EuclideanSpace.proj i : Param n →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffOn.mul (hφ i))
  have hv : ContDiffOn ℝ ∞
      (fun q : Param n × Plane ↦ v ((extChartAt model p).symm q.2))
      (univ ×ˢ (extChartAt model p).target) :=
    (smooth_chart v p).comp contDiffOn_snd (fun _ h ↦ h.2)
  have hj : ContDiffOn ℝ ∞
      (Function.uncurry (fun t ↦ ((densitySmooth n φ t * v : C^∞⟮model, M; ℝ⟯) : M → ℝ) ∘
        (extChartAt model p).symm)) (univ ×ˢ (extChartAt model p).target) := by
    have hsum (t : Param n) (x : M) : (∑ i, t i • φ i) x = ∑ i, t i * φ i x := by
      change (ContMDiffMap.coeFnAddMonoidHom (∑ i, t i • φ i)) x = _
      rw [map_sum]
      simp
    convert (contDiffOn_const (c := (2 : ℝ))).mul hs |>.exp.mul hv using 1
    ext q
    change Real.exp (2 * (∑ i, q.1 i • φ i) _) * v _ = _
    rw [hsum]

  exact (contDiffOn_iteratedFDeriv_parameter
    (isOpen_extChartAt_target (I := model) p) hj k).continuousOn.mono
      (prod_mono (subset_univ Ω) Subset.rfl)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chartJetsContinuous_density (n : ℕ)
    (φ : Fin n → C^∞⟮model, M; ℝ⟯) (Ω : Set (Param n)) :
    ChartJetsContinuous Ω (densitySmooth n φ) := by
  simpa only [mul_one] using chartJetsContinuous_density_mul n φ 1 Ω

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem compact_eventually_jet_bound {P : Type*} [TopologicalSpace P]
    {Ω : Set P} (hΩ : IsOpen Ω) {A : P → C^∞⟮model, M; ℝ⟯}
    (hA : ChartJetsContinuous Ω A) {t : P} (ht : t ∈ Ω)
    (p : M) (K : Set Plane) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt model p).target) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k ((A s : M → ℝ) ∘ (extChartAt model p).symm) x‖ ≤ D := by
  let F := fun s x ↦ iteratedFDeriv ℝ k ((A s : M → ℝ) ∘ (extChartAt model p).symm) x
  have hc : ContinuousOn (F t) K := (hA p k).comp
    (continuousOn_const.prodMk continuousOn_id) (fun x hx ↦ ⟨ht, hKt hx⟩)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  apply (hK.eventually_forall_of_forall_eventually (P := fun s x ↦ ‖F s x‖ < max B 0 + 1) ?_).mono
    (fun s hs x hx ↦ (hs x hx).le)
  intro x hx
  have hcont := (hA p k).continuousAt (x := (t, x))
    ((hΩ.prod (isOpen_extChartAt_target (I := model) p)).mem_nhds ⟨ht, hKt hx⟩)
  exact hcont.norm.eventually (gt_mem_nhds
    (((hB x hx).trans (le_max_left B 0)).trans_lt (lt_add_one _)))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem compact_eventually_matrix_bound {P I : Type*} [TopologicalSpace P] [Fintype I]
    {Ω : Set P} (hΩ : IsOpen Ω) {Z : P → I → I → C^∞⟮model, M; ℝ⟯}
    (hZ : ∀ i j, ChartJetsContinuous Ω (fun s ↦ Z s i j)) {t : P} (ht : t ∈ Ω)
    (p : M) (K : Set Plane) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt model p).target) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s in 𝓝 t, ∀ i j, ∀ k ≤ 6, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k ((Z s i j : M → ℝ) ∘ (extChartAt model p).symm) x‖ ≤ D := by
  classical
  have h (a : I × I × Fin 7) :=
    compact_eventually_jet_bound hΩ (hZ a.1 a.2.1) ht p K hK hKt a.2.2.val
  choose B hB hbound using h
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ ↦ hB a), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with s hs i j k hk x hx
  let a : I × I × Fin 7 := ⟨i, j, ⟨k, by omega⟩⟩
  exact (hs a x hx).trans (Finset.single_le_sum (fun a _ ↦ hB a) (Finset.mem_univ a))

private theorem chart_jets_continuous_of_system {P I : Type*}
    [TopologicalSpace P] [Fintype I]
    (g : SmoothMetric M) {Ω : Set P} (hΩ : IsOpen Ω)
    (u : P → I → C^∞⟮model, M; ℝ⟯) (Z : P → I → I → C^∞⟮model, M; ℝ⟯)
    (hu : ∀ i, ContinuousOn (fun s ↦ smoothToH1 g (u s i)) Ω)
    (hZ : ∀ i j, ChartJetsContinuous Ω (fun s ↦ Z s i j))
    (heq : ∀ t ∈ Ω, ∀ i, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (u t i)) (smoothToH1 g v) =
        inner ℝ (h1ToL2 g (smoothToH1 g (u t i)) +
          ∑ j, continuousL2Multiplier (riemannianVolume g) (smoothContinuous (Z t i j))
            (h1ToL2 g (smoothToH1 g (u t j)))) (h1ToL2 g (smoothToH1 g v))) :
    ∀ (p : M) (i : I), ∀ k ≤ 2, ContinuousOn
      (fun q : P × Plane ↦ iteratedFDeriv ℝ k ((u q.1 i : M → ℝ) ∘
        (extChartAt model p).symm) q.2) (Ω ×ˢ (extChartAt model p).target) := by
  intro p i k hk q hq
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hq.2)
  have hlim := tendstoUniformlyOn_chart_twoJets_of_h1_system g P I (𝓝 q.1) u (u q.1) Z
    (fun j ↦ (hu j).continuousAt (hΩ.mem_nhds hq.1))
    (Filter.eventually_of_mem (hΩ.mem_nhds hq.1) (fun t ht ↦ heq t ht))
    (fun p K hK hKt ↦ compact_eventually_matrix_bound hΩ hZ hq.1 p K hK hKt)
    p (Metric.closedBall q.2 r) (isCompact_closedBall _ _) hball i k hk
  have hc : ContinuousAt (iteratedFDeriv ℝ k ((u q.1 i : M → ℝ) ∘
      (extChartAt model p).symm)) q.2 :=
    ((smooth_chart (u q.1 i) p).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hq.2)).continuousAt_iteratedFDeriv (by simp)
  have hs : Filter.Tendsto (Prod.snd : P × Plane → Plane) (𝓝 q)
      (𝓝[Metric.closedBall q.2 r] q.2) := by
    rw [nhdsWithin_eq_nhds.mpr (Metric.closedBall_mem_nhds _ hr)]
    exact continuousAt_snd
  have hlim' : TendstoUniformlyOn
      (fun s : P × Plane ↦ iteratedFDeriv ℝ k ((u s.1 i : M → ℝ) ∘ (extChartAt model p).symm))
      (iteratedFDeriv ℝ k ((u q.1 i : M → ℝ) ∘ (extChartAt model p).symm))
      (𝓝 q) (Metric.closedBall q.2 r) := by
    intro V hV
    exact continuousAt_fst.eventually (hlim V hV)
  have hjoint : ContinuousAt
      (fun s : P × Plane ↦ iteratedFDeriv ℝ k ((u s.1 i : M → ℝ) ∘
        (extChartAt model p).symm) s.2) q :=
    hlim'.tendsto_comp hc.continuousWithinAt hs
  exact hjoint.continuousWithinAt

private theorem coefficient_fderiv
    {A P : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] A) (lam : P → ℝ) (t e : P)
    (hlam : DifferentiableAt ℝ lam t) :
    fderiv ℝ (fun s ↦ lam s • NormedSpace.exp ((2 : ℝ) • L s)) t e =
      (fderiv ℝ lam t e) • NormedSpace.exp ((2 : ℝ) • L t) +
        lam t • (NormedSpace.exp ((2 : ℝ) • L t) * ((2 : ℝ) • L e)) := by
  simpa only [map_zero, sub_zero] using relativeCoefficient_fderiv L lam 0 t e hlam

private theorem coefficient_second_fderiv
    {A P : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : P →L[ℝ] A) (lam : P → ℝ) (t d e : P)
    (hlam : ContDiffAt ℝ 2 lam t) :
    fderiv ℝ (fun s ↦ fderiv ℝ
      (fun q ↦ lam q • NormedSpace.exp ((2 : ℝ) • L q)) s e) t d =
      (fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) • NormedSpace.exp ((2 : ℝ) • L t) +
        (fderiv ℝ lam t e) • (NormedSpace.exp ((2 : ℝ) • L t) * ((2 : ℝ) • L d)) +
        (fderiv ℝ lam t d) • (NormedSpace.exp ((2 : ℝ) • L t) * ((2 : ℝ) • L e)) +
        lam t • ((NormedSpace.exp ((2 : ℝ) • L t) * ((2 : ℝ) • L d)) * ((2 : ℝ) • L e)) := by
  let E : P → A := fun s ↦ NormedSpace.exp ((2 : ℝ) • L s)
  have hE := (hasFDerivAt_exp (𝕂 := ℝ)).comp t (((2 : ℝ) • L).hasFDerivAt)
  have hle₁ : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ lam s e) t :=
    (hlam.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hf := ((hle₁.differentiableAt (by norm_num)).hasFDerivAt.smul hE).add
    ((hlam.differentiableAt (by norm_num)).hasFDerivAt.smul
      (hE.mul_const ((2 : ℝ) • L e)))
  have heq : (fun s ↦ fderiv ℝ (fun q ↦ lam q • E q) s e) =ᶠ[𝓝 t]
      (fun s ↦ (fderiv ℝ lam s e) • E s + lam s • (E s * ((2 : ℝ) • L e))) := by
    filter_upwards [hlam.eventually (by norm_num)] with s hs
    exact coefficient_fderiv L lam s e (hs.differentiableAt (by norm_num))
  have hd := congrArg (fun K : P →L[ℝ] A ↦ K d)
    (hf.congr_of_eventuallyEq heq).fderiv
  simpa [E, Function.comp_def, mul_comm, add_comm, add_left_comm, add_assoc] using hd

private def potential0 (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (lam : Param n → ℝ) (t : Param n) : C^∞⟮model, M; ℝ⟯ :=
  lam t • densitySmooth n φ t

private def potential1 (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (lam : Param n → ℝ) (a t : Param n) : C^∞⟮model, M; ℝ⟯ :=
  (fderiv ℝ lam t a) • densitySmooth n φ t +
    (2 * lam t) • (densitySmooth n φ t * (∑ i, a i • φ i))

private def potential2 (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (lam : Param n → ℝ) (d e t : Param n) : C^∞⟮model, M; ℝ⟯ :=
  (fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) • densitySmooth n φ t +
    (2 * fderiv ℝ lam t e) • (densitySmooth n φ t * (∑ i, d i • φ i)) +
    (2 * fderiv ℝ lam t d) • (densitySmooth n φ t * (∑ i, e i • φ i)) +
    (4 * lam t) • (densitySmooth n φ t * ((∑ i, d i • φ i) * (∑ i, e i • φ i)))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem potential0_continuous (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (lam : Param n → ℝ) (t : Param n) :
    smoothContinuous (potential0 n φ lam t) = lam t • conformalDensity n φ t := by
  ext x
  change lam t * Real.exp (2 * (∑ i, t i • φ i) x) = lam t * conformalDensity n φ t x
  rw [conformalDensity_apply]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem potential_derivatives (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (lam : Param n → ℝ) (t d e : Param n) (hlam : ContDiffAt ℝ 2 lam t) :
    fderiv ℝ (fun s ↦ lam s • conformalDensity n φ s) t e =
      smoothContinuous (potential1 n φ lam e t) ∧
    fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ lam q • conformalDensity n φ q) s e) t d =
      smoothContinuous (potential2 n φ lam d e t) := by
  constructor
  · rw [show (fun s ↦ lam s • conformalDensity n φ s) =
      (fun s ↦ lam s • NormedSpace.exp ((2 : ℝ) • conformalLinear n φ s)) from rfl,
      coefficient_fderiv _ _ _ _ (hlam.differentiableAt (by norm_num))]
    ext x
    change ((fderiv ℝ lam t e) • conformalDensity n φ t +
      lam t • (conformalDensity n φ t * ((2 : ℝ) • conformalLinear n φ e))) x = _
    simp only [smoothContinuous, potential1, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      conformalDensity_apply, conformalLinear_apply, smul_eq_mul]
    change _ = (fderiv ℝ lam t e) * Real.exp (2 * (∑ i, t i • φ i) x) +
      (2 * lam t) * (Real.exp (2 * (∑ i, t i • φ i) x) * (∑ i, e i • φ i) x)
    ring
  · rw [show (fun s ↦ lam s • conformalDensity n φ s) =
      (fun s ↦ lam s • NormedSpace.exp ((2 : ℝ) • conformalLinear n φ s)) from rfl,
      coefficient_second_fderiv _ _ _ _ _ hlam]
    ext x
    change ((fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) • conformalDensity n φ t +
      (fderiv ℝ lam t e) • (conformalDensity n φ t * ((2 : ℝ) • conformalLinear n φ d)) +
      (fderiv ℝ lam t d) • (conformalDensity n φ t * ((2 : ℝ) • conformalLinear n φ e)) +
      lam t • ((conformalDensity n φ t * ((2 : ℝ) • conformalLinear n φ d)) *
        ((2 : ℝ) • conformalLinear n φ e))) x = _
    simp only [smoothContinuous, potential2, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      conformalDensity_apply, conformalLinear_apply, smul_eq_mul]
    change _ = (fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) * Real.exp (2 * (∑ i, t i • φ i) x) +
      (2 * fderiv ℝ lam t e) * (Real.exp (2 * (∑ i, t i • φ i) x) * (∑ i, d i • φ i) x) +
      (2 * fderiv ℝ lam t d) * (Real.exp (2 * (∑ i, t i • φ i) x) * (∑ i, e i • φ i) x) +
      (4 * lam t) * (Real.exp (2 * (∑ i, t i • φ i) x) *
        ((∑ i, d i • φ i) x * (∑ i, e i • φ i) x))
    ring

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem potential_chartJets (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (Ω : Set (Param n)) (lam : Param n → ℝ) (hΩ : IsOpen Ω)
    (hlam : ContDiffOn ℝ 2 lam Ω) :
    ChartJetsContinuous Ω (potential0 n φ lam) ∧
    (∀ a, ChartJetsContinuous Ω (potential1 n φ lam a)) ∧
    (∀ d e, ChartJetsContinuous Ω (potential2 n φ lam d e)) := by
  have hd (a : Param n) : ContDiffOn ℝ 1 (fun t ↦ fderiv ℝ lam t a) Ω :=
    (hlam.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hdd (d e : Param n) : ContinuousOn
      (fun t ↦ fderiv ℝ (fun s ↦ fderiv ℝ lam s e) t d) Ω :=
    ((hd e).continuousOn_fderiv_of_isOpen hΩ (by norm_num)).clm_apply continuousOn_const
  refine ⟨chartJetsContinuous_smul hlam.continuousOn (chartJetsContinuous_density n φ Ω), ?_, ?_⟩
  · intro a
    exact chartJetsContinuous_add
      (chartJetsContinuous_smul (hd a).continuousOn (chartJetsContinuous_density n φ Ω))
      (chartJetsContinuous_smul (continuousOn_const.mul hlam.continuousOn)
        (chartJetsContinuous_density_mul n φ _ Ω))
  · intro d e
    exact chartJetsContinuous_add (chartJetsContinuous_add (chartJetsContinuous_add
      (chartJetsContinuous_smul (hdd d e) (chartJetsContinuous_density n φ Ω))
      (chartJetsContinuous_smul (continuousOn_const.mul (hd e).continuousOn)
        (chartJetsContinuous_density_mul n φ _ Ω)))
      (chartJetsContinuous_smul (continuousOn_const.mul (hd d).continuousOn)
        (chartJetsContinuous_density_mul n φ _ Ω)))
      (chartJetsContinuous_smul (continuousOn_const.mul hlam.continuousOn)
        (chartJetsContinuous_density_mul n φ _ Ω))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smoothContinuous_add (u v : C^∞⟮model, M; ℝ⟯) :
    smoothContinuous (u + v) = smoothContinuous u + smoothContinuous v := rfl

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smoothContinuous_zero : smoothContinuous (0 : C^∞⟮model, M; ℝ⟯) = 0 := rfl

private theorem multiplier_one_add (g : SmoothMetric M) (b : C(M, ℝ))
    (w : Lp ℝ 2 (riemannianVolume g)) :
    continuousL2Multiplier (riemannianVolume g) (1 + b) w =
      w + continuousL2Multiplier (riemannianVolume g) b w := by
  rw [map_add, add_apply, map_one]
  rfl

private theorem sum_multiplier_single (g : SmoothMetric M) {I : Type*} [Fintype I]
    [DecidableEq I] (u : I → C^∞⟮model, M; ℝ⟯) (a : I) (c : C^∞⟮model, M; ℝ⟯) :
    (∑ j, continuousL2Multiplier (riemannianVolume g) (smoothContinuous ((Pi.single a c : I → C^∞⟮model, M; ℝ⟯) j))
      (h1ToL2 g (smoothToH1 g (u j)))) =
    continuousL2Multiplier (riemannianVolume g) (smoothContinuous c)
      (h1ToL2 g (smoothToH1 g (u a))) := by
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hba
    simp only [Pi.single_eq_of_ne hba, smoothContinuous_zero, map_zero, zero_apply]
  · simp

private theorem sum_multiplier_add (g : SmoothMetric M) {I : Type*} [Fintype I]
    (u : I → C^∞⟮model, M; ℝ⟯) (c d : I → C^∞⟮model, M; ℝ⟯) :
    (∑ j, continuousL2Multiplier (riemannianVolume g) (smoothContinuous ((c + d) j))
      (h1ToL2 g (smoothToH1 g (u j)))) =
    (∑ j, continuousL2Multiplier (riemannianVolume g) (smoothContinuous (c j))
      (h1ToL2 g (smoothToH1 g (u j)))) +
    (∑ j, continuousL2Multiplier (riemannianVolume g) (smoothContinuous (d j))
      (h1ToL2 g (smoothToH1 g (u j)))) := by
  simp only [Pi.add_apply, smoothContinuous_add, map_add, add_apply,
    Finset.sum_add_distrib]

private abbrev JetIndex (n : ℕ) := Unit ⊕ (Fin n ⊕ (Fin n × Fin n))

private def jetFamily {n : ℕ} (U : Param n → C^∞⟮model, M; ℝ⟯)
    (V : Param n → Fin n → C^∞⟮model, M; ℝ⟯)
    (W : Param n → Fin n → Fin n → C^∞⟮model, M; ℝ⟯)
    (t : Param n) : JetIndex n → C^∞⟮model, M; ℝ⟯
  | .inl _ => U t
  | .inr (.inl i) => V t i
  | .inr (.inr (i, j)) => W t i j

private def jetMatrix {n : ℕ}
    (B : Param n → C^∞⟮model, M; ℝ⟯)
    (B1 : Param n → Fin n → C^∞⟮model, M; ℝ⟯)
    (B2 : Param n → Fin n → Fin n → C^∞⟮model, M; ℝ⟯)
    (t : Param n) : JetIndex n → JetIndex n → C^∞⟮model, M; ℝ⟯
  | .inl _ => Pi.single (.inl ()) (B t)
  | .inr (.inl i) => Pi.single (.inr (.inl i)) (B t) + Pi.single (.inl ()) (B1 t i)
  | .inr (.inr (i, j)) =>
      Pi.single (.inr (.inr (i, j))) (B t) + Pi.single (.inr (.inl i)) (B1 t j) +
      Pi.single (.inr (.inl j)) (B1 t i) + Pi.single (.inl ()) (B2 t i j)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem jetMatrix_chartJets {n : ℕ} {Ω : Set (Param n)}
    (B : Param n → C^∞⟮model, M; ℝ⟯)
    (B1 : Param n → Fin n → C^∞⟮model, M; ℝ⟯)
    (B2 : Param n → Fin n → Fin n → C^∞⟮model, M; ℝ⟯)
    (hB : ChartJetsContinuous Ω B)
    (hB1 : ∀ i, ChartJetsContinuous Ω (fun t ↦ B1 t i))
    (hB2 : ∀ i j, ChartJetsContinuous Ω (fun t ↦ B2 t i j)) :
    ∀ i j, ChartJetsContinuous Ω (fun t ↦ jetMatrix B B1 B2 t i j) := by
  have hsingle (a b : JetIndex n) (C : Param n → C^∞⟮model, M; ℝ⟯)
      (hC : ChartJetsContinuous Ω C) : ChartJetsContinuous Ω (fun t ↦ (Pi.single a (C t) : JetIndex n → C^∞⟮model, M; ℝ⟯) b) := by
    by_cases h : b = a
    · subst b
      simpa only [Pi.single_eq_same] using hC
    · simpa only [Pi.single_eq_of_ne h] using chartJetsContinuous_zero (M := M) Ω
  intro i j
  rcases i with _ | (i | ⟨i, k⟩)
  · exact hsingle _ j B hB
  · exact chartJetsContinuous_add (hsingle _ j B hB) (hsingle _ j _ (hB1 i))
  · exact chartJetsContinuous_add (chartJetsContinuous_add (chartJetsContinuous_add
      (hsingle _ j B hB) (hsingle _ j _ (hB1 k)))
      (hsingle _ j _ (hB1 i))) (hsingle _ j _ (hB2 i k))

/-- Assemble the three levels of the native differentiated equation as one
finite smooth potential system. Repeated parameter indices retain both terms. -/
private theorem native_jet_system {n : ℕ} (g : SmoothMetric M)
    (Ω : Set (Param n)) (hΩ : IsOpen Ω)
    (U : Param n → C^∞⟮model, M; ℝ⟯)
    (V : Param n → Fin n → C^∞⟮model, M; ℝ⟯)
    (W : Param n → Fin n → Fin n → C^∞⟮model, M; ℝ⟯)
    (b : Param n → C(M, ℝ))
    (B : Param n → C^∞⟮model, M; ℝ⟯)
    (B1 : Param n → Fin n → C^∞⟮model, M; ℝ⟯)
    (B2 : Param n → Fin n → Fin n → C^∞⟮model, M; ℝ⟯)
    (hz : ContDiffOn ℝ 2 (fun t ↦ smoothToH1 g (U t)) Ω)
    (hb : ContDiffOn ℝ 2 b Ω)
    (hweak : ∀ t ∈ Ω, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (U t)) (smoothToH1 g v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume g) (1 + b t)
          (h1ToL2 g (smoothToH1 g (U t)))) (h1ToL2 g (smoothToH1 g v)))
    (hV : ∀ t ∈ Ω, ∀ i, smoothToH1 g (V t i) =
      fderiv ℝ (fun s ↦ smoothToH1 g (U s)) t (EuclideanSpace.single i 1))
    (hW : ∀ t ∈ Ω, ∀ i j, smoothToH1 g (W t i j) =
      fderiv ℝ (fun s ↦ fderiv ℝ (fun q ↦ smoothToH1 g (U q)) s
        (EuclideanSpace.single i 1)) t (EuclideanSpace.single j 1))
    (hB : ∀ t ∈ Ω, smoothContinuous (B t) = b t)
    (hB1 : ∀ t ∈ Ω, ∀ i, smoothContinuous (B1 t i) =
      fderiv ℝ b t (EuclideanSpace.single i 1))
    (hB2 : ∀ t ∈ Ω, ∀ i j, smoothContinuous (B2 t i j) =
      fderiv ℝ (fun s ↦ fderiv ℝ b s (EuclideanSpace.single i 1)) t
        (EuclideanSpace.single j 1)) :
    ∀ t ∈ Ω, ∀ i, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (jetFamily U V W t i)) (smoothToH1 g v) =
        inner ℝ (h1ToL2 g (smoothToH1 g (jetFamily U V W t i)) +
          ∑ j, continuousL2Multiplier (riemannianVolume g)
            (smoothContinuous (jetMatrix B B1 B2 t i j))
            (h1ToL2 g (smoothToH1 g (jetFamily U V W t j))))
          (h1ToL2 g (smoothToH1 g v)) := by
  intro t ht i v
  rcases i with ⟨⟩ | (i | ⟨i, j⟩)
  · simpa only [jetMatrix, sum_multiplier_single, jetFamily, hB t ht, multiplier_one_add]
      using hweak t ht v
  · have h := (h1_weak_parameter_derivative_equations g (Param n) Ω
      (fun s ↦ smoothToH1 g (U s)) b hΩ hz hb hweak t ht
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) v).1
    rw [← hV t ht i] at h
    simpa only [jetMatrix, sum_multiplier_add, sum_multiplier_single, jetFamily,
      hB t ht, hB1 t ht, multiplier_one_add, add_assoc] using h
  · have h := (h1_weak_parameter_derivative_equations g (Param n) Ω
      (fun s ↦ smoothToH1 g (U s)) b hΩ hz hb hweak t ht
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) v).2
    rw [← hW t ht i j, ← hV t ht i, ← hV t ht j] at h
    simpa only [jetMatrix, sum_multiplier_add, sum_multiplier_single, jetFamily,
      hB t ht, hB1 t ht, hB2 t ht, multiplier_one_add, add_assoc] using h

/-- The actual conformal eigen-equation upgrades native L2 C2 dependence to
joint C2 in every spatial chart and genuine smooth pointwise derivatives. -/
theorem contDiffOn_conformal_eigenfamily
    (g : SmoothMetric M) (n : ℕ) (φ : Fin n → C^∞⟮model, M; ℝ⟯)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯)
    (hΩ : IsOpen Ω) (hlam : ContDiffOn ℝ 2 lam Ω)
    (hU : ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω)
    (heigen : ∀ t ∈ Ω,
      let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩
      ∀ x, -laplacian (U t) x = lam t * U t x) :
    (∀ p : M, ContDiffOn ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ U q.1 ((extChartAt model p).symm q.2))
      (Ω ×ˢ (extChartAt model p).target)) ∧
    ∀ t ∈ Ω, ∀ a : EuclideanSpace ℝ (Fin n), ∃ D : C^∞⟮model, M; ℝ⟯,
      h1ToL2 g (smoothToH1 g D) =
        fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t a ∧
      ∀ x, fderiv ℝ (fun s ↦ U s x) t a = D x := by
  have hz := contDiffOn_h1_conformal_eigenfamily g n φ Ω lam U hlam hU heigen
  obtain ⟨V, W, hV, hW, cV, cW⟩ := exists_native_h1_twoJet_families_conformal
    g n φ Ω lam U hΩ hlam hU heigen
  let b : Param n → C(M, ℝ) := fun t ↦ lam t • conformalDensity n φ t
  let B := potential0 n φ lam
  let B1 : Param n → Fin n → C^∞⟮model, M; ℝ⟯ :=
    fun t i ↦ potential1 n φ lam (EuclideanSpace.single i 1) t
  let B2 : Param n → Fin n → Fin n → C^∞⟮model, M; ℝ⟯ :=
    fun t i j ↦ potential2 n φ lam (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) t
  have hb : ContDiffOn ℝ 2 b Ω :=
    hlam.smul ((contDiff_conformalDensity n φ).of_le (by simp)).contDiffOn
  have hweak : ∀ t ∈ Ω, ∀ v : C^∞⟮model, M; ℝ⟯,
      inner ℝ (smoothToH1 g (U t)) (smoothToH1 g v) =
        inner ℝ (continuousL2Multiplier (riemannianVolume g) (1 + b t)
          (h1ToL2 g (smoothToH1 g (U t)))) (h1ToL2 g (smoothToH1 g v)) := by
    intro t ht v
    have hpde := fixed_laplacian_of_conformal_eigen g (∑ i, t i • φ i)
      (U t) (lam t) (heigen t ht)
    have hR := h1RieszSolution_smooth_potential g (U t) (b t) (by
      simpa only [b, ContinuousMap.smul_apply, smul_eq_mul, conformalDensity_apply] using hpde)
    nth_rw 1 [← hR]
    exact h1RieszSolution_inner g _ _
  have hsys := native_jet_system g Ω hΩ U V W b B B1 B2 hz hb hweak
    (fun t ht i ↦ (hV t ht i).1) (fun t ht i j ↦ (hW t ht i j).1)
    (fun t _ ↦ potential0_continuous n φ lam t)
    (fun t ht i ↦ (potential_derivatives n φ lam t (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) (hlam.contDiffAt (hΩ.mem_nhds ht))).1.symm)
    (fun t ht i j ↦ (potential_derivatives n φ lam t (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1) (hlam.contDiffAt (hΩ.mem_nhds ht))).2.symm)
  have hcoeff := potential_chartJets n φ Ω lam hΩ hlam
  have hjets := chart_jets_continuous_of_system g hΩ (jetFamily U V W) (jetMatrix B B1 B2)
    (fun i ↦ by
      rcases i with _ | (i | ⟨i, j⟩)
      · exact hz.continuousOn
      · exact (cV i).continuousOn
      · exact cW i j)
    (jetMatrix_chartJets B B1 B2 hcoeff.1
      (fun i ↦ hcoeff.2.1 (EuclideanSpace.single i 1))
      (fun i j ↦ hcoeff.2.2 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))) hsys
  apply contDiffOn_of_L2_parameter_jets g n Ω U V W hΩ hU
    (fun t ht i ↦ (hV t ht i).2) (fun t ht i j ↦ (hW t ht i j).2)
  · exact fun p k hk ↦ hjets p (.inl ()) k hk
  · exact fun p i k hk ↦ hjets p (.inr (.inl i)) k (hk.trans (by omega))
  · intro p i j
    have h := hjets p (.inr (.inr (i, j))) 0 (by omega)
    simpa only [Function.comp_def, jetFamily, continuousMultilinearCurryFin0_apply,
      iteratedFDeriv_zero_apply] using
      (continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.comp_continuousOn h

end CriticalPoint
