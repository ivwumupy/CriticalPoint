module

public import CriticalPoint.Analysis.ConformalParametricRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual conformal eigenfamily derivatives

A supplied eigenfamily on an open finite-dimensional parameter neighborhood of
zero has C² eigenvalues and C² native L² classes in the original Riemannian
volume. Its spatial slices are smooth and satisfy the eigen-equation for the
actual metric `expConformalMetric g (∑ i, t i • φ i) ... 1`. If the original
L² norm is constantly one, the directional derivative in direction `a` satisfies
`D_a lam(0) = -2 * lam(0) * c`, where
`η = ∑ i, a i • φ i` and `c = ∫ η * U(0)² dV_g`.

The smooth representative `v` of the native derivative is also the pointwise
parameter derivative. It solves `(-Δ_g - lam(0)) v = 2 * lam(0) * (η-c) * U(0)`,
is orthogonal to `U(0)` in the original volume, and its chart differential is
the parameter derivative of the chart differential of the eigenfamily.
These identities do not require a positive or simple eigenvalue.

The proof first uses `contDiffOn_conformal_eigenfamily` to obtain the smooth
representative and joint chart C² regularity. The conformal Laplacian law gives
`R_g (M_(1+b(t)) J(U(t))) = J(U(t))`, with
`b(t) = lam(t) * exp(2 * ∑ i, t i * φ i)` and the native smooth-to-L² map `J`.
Differentiate this bounded identity using `continuousL2MultiplierCLM`.
`geometricResolvent_eq_smooth_iff` and full support of the original volume
recover the pointwise differentiated equation. Green pairing against `U(0)`
then computes the eigenvalue derivative; differentiating the fixed-volume norm
computes orthogonality. Symmetry of the joint second Fréchet derivative gives
the parameter/spatial first-derivative interchange using only C² regularity.

This is the actual parameter response needed by the Uhlenbeck genericity route
cited in Gu–Yau, `critical-points.pdf`, p. 2: see Uhlenbeck (1976), Proposition
2.10, pp. 1067–1069, and the conformal variation following Theorem 8, p. 1076.
The final eigenbranch and finite-band density assemblies construct the supplied
family hypotheses separately. All Laplacians, L² classes and integrals here use
the production manifold, smooth metrics, Levi-Civita operators and Riemannian
volume, with the exact metric bundle instances in the hypotheses and conclusion.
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

private theorem smooth_metricL2_inner (g : SmoothMetric M)
    (u v : C^∞⟮model, M; ℝ⟯) :
    inner ℝ (h1ToL2 g (smoothToH1 g u)) (h1ToL2 g (smoothToH1 g v)) =
      ∫ x, u x * v x ∂riemannianVolume g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h1ToL2_coeFn g u, h1ToL2_coeFn g v] with x hu hv
  simp only [hu, hv, Real.inner_apply]

private theorem smooth_metricL2_injective (g : SmoothMetric M) :
    Function.Injective (fun u : C^∞⟮model, M; ℝ⟯ ↦ h1ToL2 g (smoothToH1 g u)) := by
  intro u v h
  change h1ToL2 g (smoothToH1 g u) = h1ToL2 g (smoothToH1 g v) at h
  have hu := h1ToL2_coeFn g u
  have hv := h1ToL2_coeFn g v
  rw [h] at hu
  apply Subtype.ext
  exact (riemannianVolume g).eq_of_ae_eq (hu.symm.trans hv)
    u.contMDiff.continuous v.contMDiff.continuous

/-- Differentiate the bounded native resolvent, then recover its smooth source. -/
private theorem differentiated_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SmoothMetric M) (U : E → C^∞⟮model, M; ℝ⟯) (b : E → C(M, ℝ))
    (t a : E) (lam : ℝ) (d v : C^∞⟮model, M; ℝ⟯)
    (hU : DifferentiableAt ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t)
    (hb : DifferentiableAt ℝ b t)
    (hbt : b t = ContinuousMap.const M lam)
    (hdb : fderiv ℝ b t a = (⟨d, d.contMDiff.continuous⟩ : C(M, ℝ)))
    (hv : h1ToL2 g (smoothToH1 g v) =
      fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) t a)
    (hpde : ∀ᶠ s in 𝓝 t,
      letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ x, -laplacian (U s) x = b s x * U s x) :
    smoothOneSubLaplacian g v = (1 + lam) • v + d * U t := by
  let J : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] Lp ℝ 2 (riemannianVolume g) :=
    (h1ToL2 g).toLinearMap.comp (smoothToH1 g)
  let z : E → Lp ℝ 2 (riemannianVolume g) := fun s ↦ J (U s)
  let T := continuousL2MultiplierCLM (riemannianVolume g)
  have hm := T.hasFDerivAt.comp t ((hasFDerivAt_const (1 : C(M, ℝ)) t).add hb.hasFDerivAt)
  have hR := (geometricResolvent g).hasFDerivAt.comp t (hm.clm_apply hU.hasFDerivAt)
  have heq : z =ᶠ[𝓝 t] fun s ↦ geometricResolvent g (T (1 + b s) (z s)) := by
    filter_upwards [hpde] with s hs
    exact (congrArg (h1ToL2 g) (h1RieszSolution_smooth_potential g (U s) (b s) hs)).symm
  have hw := congrArg (fun L : E →L[ℝ] Lp ℝ 2 (riemannianVolume g) ↦ L a)
    ((hR.congr_of_eventuallyEq heq).unique hU.hasFDerivAt)
  have hconst : (1 : C(M, ℝ)) + b t = ContinuousMap.const M (1 + lam) := by
    rw [hbt]
    ext x
    rfl
  have hw' : geometricResolvent g ((1 + lam) • J v + J (d * U t)) = J v := by
    simpa only [ContinuousLinearMap.comp_apply, add_apply, Function.comp_apply, Pi.add_apply,
      ContinuousLinearMap.flip_apply, zero_apply, zero_add,
      T, continuousL2MultiplierCLM_apply, hconst, hdb, ← hv, multiplier_const,
      multiplier_smooth, z, J, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using hw
  apply smooth_metricL2_injective g
  change J (smoothOneSubLaplacian g v) = J ((1 + lam) • v + d * U t)
  rw [map_add, map_smul]
  exact ((geometricResolvent_eq_smooth_iff g _ v).mp hw').symm

omit [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Joint C² regularity identifies the mixed first derivatives in a chart. -/
private theorem mixed_chart_derivative
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P × E → ℝ) (t : P) (z : E) (a : P)
    (hf : ContDiffAt ℝ 2 f (t, z)) :
    fderiv ℝ (fun s ↦ fderiv ℝ (fun y ↦ f (s, y)) z) t a =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun s ↦ f (s, y)) t a) z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hparam : (fun s ↦ fderiv ℝ (fun y ↦ f (s, y)) z) =ᶠ[𝓝 t]
      fun s ↦ (fderiv ℝ f (s, z)).comp (ContinuousLinearMap.inr ℝ P E) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hf.eventually (by norm_num))] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)).fderiv
  have hspace : (fun y ↦ fderiv ℝ (fun s ↦ f (s, y)) t a) =ᶠ[𝓝 z]
      fun y ↦ fderiv ℝ f (t, y) (a, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hf.eventually (by norm_num))] with y hy
    have hd := ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)).fderiv
    exact congrArg (fun L : P →L[ℝ] ℝ ↦ L a) hd
  have hl := (hdf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)).clm_comp
    (hasFDerivAt_const (ContinuousLinearMap.inr ℝ P E) t)
  have hr := (hdf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)).clm_apply
    (hasFDerivAt_const (a, (0 : E)) z)
  rw [(hl.congr_of_eventuallyEq hparam).fderiv,
    (hr.congr_of_eventuallyEq hspace).fderiv]
  ext e
  simpa using (hf.isSymmSndFDerivAt (by norm_num)).eq (a, 0) (0, e)

/-- For an actual normalized conformal eigenfamily, compute the eigenvalue
variation and identify its smooth orthogonal response, including chart first jets.
Normalization and every displayed integral use the original Riemannian volume. -/
theorem conformal_eigenfamily_parameter_response (g : SmoothMetric M) (n : ℕ)
    (φ : Fin n → C^∞⟮model, M; ℝ⟯) :
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n) → C^∞⟮model, M; ℝ⟯),
    IsOpen Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
    ContDiffOn ℝ 2 lam Ω →
    ContDiffOn ℝ 2 (fun t ↦ h1ToL2 g (smoothToH1 g (U t))) Ω →
    (∀ t ∈ Ω,
      let Φ : C^∞⟮model, M; ℝ⟯ := ∑ i, t i • φ i
      letI _metricT : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨(expConformalMetric g Φ Φ.contMDiff 1).toRiemannianMetric⟩;
      ∀ x, -laplacian (U t) x = lam t * U t x) →
    (∀ t ∈ Ω, ‖h1ToL2 g (smoothToH1 g (U t))‖ = 1) →
    (letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     ∀ a : EuclideanSpace ℝ (Fin n),
       let η : C^∞⟮model, M; ℝ⟯ := ∑ i, a i • φ i
       let c := ∫ x, η x * (U 0 x) ^ 2 ∂riemannianVolume g
       fderiv ℝ lam 0 a = -2 * lam 0 * c ∧
       ∃ v : C^∞⟮model, M; ℝ⟯,
         h1ToL2 g (smoothToH1 g v) =
           fderiv ℝ (fun s ↦ h1ToL2 g (smoothToH1 g (U s))) 0 a ∧
         (∀ x, fderiv ℝ (fun s ↦ U s x) 0 a = v x) ∧
         (∀ x, -laplacian v x - lam 0 * v x =
           2 * lam 0 * (η x - c) * U 0 x) ∧
         (∫ x, v x * U 0 x ∂riemannianVolume g) = 0 ∧
         ∀ (p : M) (z : Plane), z ∈ (extChartAt model p).target →
           fderiv ℝ (fun s ↦ fderiv ℝ ((U s : M → ℝ) ∘ (extChartAt model p).symm) z) 0 a =
             fderiv ℝ ((v : M → ℝ) ∘ (extChartAt model p).symm) z) := by
  intro Ω lam U hΩ h0 hlam hU heigen hnorm
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro a
  let η : C^∞⟮model, M; ℝ⟯ := ∑ i, a i • φ i
  let c := ∫ x, η x * (U 0 x) ^ 2 ∂riemannianVolume g
  change fderiv ℝ lam 0 a = -2 * lam 0 * c ∧ _
  obtain ⟨hchart, hrep⟩ := contDiffOn_conformal_eigenfamily g n φ Ω lam U hΩ hlam hU heigen
  obtain ⟨v, hv, hpoint⟩ := hrep 0 h0 a
  let L := conformalLinear n φ
  let b : EuclideanSpace ℝ (Fin n) → C(M, ℝ) :=
    fun t ↦ lam t • conformalDensity n φ t
  have hb : ContDiffOn ℝ 2 b Ω :=
    hlam.smul ((contDiff_conformalDensity n φ).of_le (by simp)).contDiffOn
  have hbt : b 0 = ContinuousMap.const M (lam 0) := by
    simp only [b, conformalDensity, map_zero, smul_zero, NormedSpace.exp_zero]
    ext x
    simp
  let d : C^∞⟮model, M; ℝ⟯ := (fderiv ℝ lam 0 a) • 1 + (2 * lam 0) • η
  have hdb : fderiv ℝ b 0 a = (⟨d, d.contMDiff.continuous⟩ : C(M, ℝ)) := by
    have hLin := (L.hasFDerivAt (x := 0)).const_smul (2 : ℝ)
    have hExp := (hasFDerivAt_exp (𝕂 := ℝ)).comp 0 hLin
    have hMul := ((hlam.contDiffAt (hΩ.mem_nhds h0)).differentiableAt (by norm_num)).hasFDerivAt.smul hExp
    have hd := congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ] C(M, ℝ) ↦ K a) hMul.fderiv
    change fderiv ℝ b 0 a = _ at hd
    rw [hd]
    ext x
    simp [d, L, η, conformalLinear_apply, Function.comp_apply]
    ring
  have hpde : ∀ᶠ t in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ∀ x, -laplacian (U t) x = b t x * U t x := by
    filter_upwards [hΩ.mem_nhds h0] with t ht
    simpa only [b, ContinuousMap.smul_apply, smul_eq_mul, conformalDensity_apply] using
      fixed_laplacian_of_conformal_eigen g (∑ i, t i • φ i) (U t) (lam t) (heigen t ht)
  have hUd := (hU.contDiffAt (hΩ.mem_nhds h0)).differentiableAt (by norm_num)
  have hshift := differentiated_shift g U b 0 a (lam 0) d v hUd
    ((hb.contDiffAt (hΩ.mem_nhds h0)).differentiableAt (by norm_num)) hbt hdb hv hpde
  have heigen0 : ∀ x, -laplacian (U 0) x = lam 0 * U 0 x := by
    have h := fixed_laplacian_of_conformal_eigen g (∑ i, (0 : EuclideanSpace ℝ (Fin n)) i • φ i)
      (U 0) (lam 0) (heigen 0 h0)
    simpa using h
  have hshift0 : smoothOneSubLaplacian g (U 0) = (1 + lam 0) • U 0 := by
    apply Subtype.ext
    funext x
    change U 0 x - laplacian (U 0) x = (1 + lam 0) * U 0 x
    have hx := heigen0 x
    linarith
  let J : C^∞⟮model, M; ℝ⟯ →ₗ[ℝ] Lp ℝ 2 (riemannianVolume g) :=
    (h1ToL2 g).toLinearMap.comp (smoothToH1 g)
  have hgreen : inner ℝ (J (smoothOneSubLaplacian g v)) (J (U 0)) =
      inner ℝ (J v) (J (smoothOneSubLaplacian g (U 0))) := by
    calc
      _ = inner ℝ (J (U 0)) (J (smoothOneSubLaplacian g v)) := real_inner_comm _ _
      _ = inner ℝ (smoothToH1 g (U 0)) (smoothToH1 g v) :=
        (h1_green_pairing g (smoothToH1 g (U 0)) v).symm
      _ = inner ℝ (smoothToH1 g v) (smoothToH1 g (U 0)) := real_inner_comm _ _
      _ = _ := h1_green_pairing g (smoothToH1 g v) (U 0)
  have hforcing : inner ℝ (J (d * U 0)) (J (U 0)) = 0 := by
    rw [hshift, hshift0, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_right] at hgreen
    linarith
  have hunit : inner ℝ (J (U 0)) (J (U 0)) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖h1ToL2 g (smoothToH1 g (U 0))‖ ^ 2 = 1
    rw [hnorm 0 h0]
    norm_num
  have hc : inner ℝ (J (η * U 0)) (J (U 0)) = c := by
    change inner ℝ (h1ToL2 g (smoothToH1 g (η * U 0)))
      (h1ToL2 g (smoothToH1 g (U 0))) = c
    rw [smooth_metricL2_inner]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change (η x * U 0 x) * U 0 x = η x * U 0 x ^ 2
      ring
  have hdprod : d * U 0 = (fderiv ℝ lam 0 a) • U 0 + (2 * lam 0) • (η * U 0) := by
    apply Subtype.ext
    funext x
    change (fderiv ℝ lam 0 a * 1 + (2 * lam 0) * η x) * U 0 x =
      fderiv ℝ lam 0 a * U 0 x + (2 * lam 0) * (η x * U 0 x)
    ring
  have hlam' : fderiv ℝ lam 0 a = -2 * lam 0 * c := by
    rw [hdprod, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hunit, hc] at hforcing
    linarith
  have horth : (∫ x, v x * U 0 x ∂riemannianVolume g) = 0 := by
    have hconst : (fun t ↦ inner ℝ (J (U t)) (J (U t))) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hΩ.mem_nhds h0] with t ht
      rw [real_inner_self_eq_norm_sq]
      change ‖h1ToL2 g (smoothToH1 g (U t))‖ ^ 2 = 1
      rw [hnorm t ht]
      norm_num
    change (fun t ↦ inner ℝ (h1ToL2 g (smoothToH1 g (U t)))
      (h1ToL2 g (smoothToH1 g (U t)))) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) at hconst
    have hi := fderiv_inner_apply ℝ hUd hUd a
    rw [hconst.fderiv_eq] at hi
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, ← hv] at hi
    rw [real_inner_comm (h1ToL2 g (smoothToH1 g (U 0)))
      (h1ToL2 g (smoothToH1 g v))] at hi
    rw [← smooth_metricL2_inner, real_inner_comm]
    linarith only [hi]
  refine ⟨hlam', v, hv, hpoint, ?_, horth, ?_⟩
  · intro x
    have h := congrArg (fun w : C^∞⟮model, M; ℝ⟯ ↦ w x) hshift
    change v x - laplacian v x = (1 + lam 0) * v x +
      (fderiv ℝ lam 0 a * 1 + (2 * lam 0) * η x) * U 0 x at h
    rw [hlam'] at h
    change -laplacian v x - lam 0 * v x = 2 * lam 0 * (η x - c) * U 0 x
    nlinarith [h]
  · intro p z hz
    have hcz := (hchart p).contDiffAt (x := (0, z))
      ((hΩ.prod (isOpen_extChartAt_target (I := model) p)).mem_nhds ⟨h0, hz⟩)
    have hm := mixed_chart_derivative
      (fun q : EuclideanSpace ℝ (Fin n) × Plane ↦ U q.1 ((extChartAt model p).symm q.2))
      0 z a hcz
    simpa only [hpoint, Function.comp_def] using hm

end CriticalPoint
