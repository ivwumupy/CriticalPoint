module

public import CriticalPoint.Geometry.IsothermalCoordinates
public import CriticalPoint.Geometry.IsothermalLaplacian
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import CriticalPoint.Analysis.CoefficientRescaling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-! Centered isothermal coordinates at the wavelength scale in §6.1. -/

@[expose] public section
noncomputable section
open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

private def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private def affineDiffeomorph (a : ℂ) (r : ℝ) (hr : r ≠ 0) :
    Diffeomorph model 𝓘(ℝ, ℂ) Plane ℂ ∞ where
  toEquiv :=
    { toFun := fun x ↦ a + r • planeToComplex x
      invFun := fun z ↦ planeToComplex.symm (r⁻¹ • (z - a))
      left_inv := fun x ↦ by simp [hr]
      right_inv := fun z ↦ by simp [hr] }
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    exact contDiff_const.add (planeToComplex.toContinuousLinearEquiv.contDiff.const_smul r)
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    exact planeToComplex.symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

private def inverseIsothermalChart (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) model ℂ M ∞ where
  toPartialEquiv := c.symm.toPartialEquiv
  open_source := c.open_target
  open_target := c.open_source
  contMDiffOn_toFun := hc'
  contMDiffOn_invFun := hc

omit [IsManifold model ∞ M] in
private theorem mfderiv_rescaled_chart (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target)
    (a : ℂ) (r : ℝ) (x : Plane) (hx : a + r • planeToComplex x ∈ c.target) (v : Plane) :
    (mfderiv model model (c.symm ∘ fun y ↦ a + r • planeToComplex y) x)
      ((NormedSpace.fromTangentSpace x).symm v) =
    (mfderiv 𝓘(ℝ, ℂ) model c.symm (a + r • planeToComplex x))
      ((NormedSpace.fromTangentSpace (a + r • planeToComplex x)).symm (r • planeToComplex v)) := by
  have hc₁ := ((hc _ hx).contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd : HasFDerivAt (fun y : Plane ↦ a + r • planeToComplex y)
      (r • planeToComplex.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    ((planeToComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (x := x)).const_smul r).const_add a
  have hcomp := mfderiv_comp x hc₁ hd.hasMFDerivAt.mdifferentiableAt
  rw [hcomp]
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

private theorem eventually_image_small {a : ℕ → ℂ} {z : ℂ}
    (ha : Tendsto a atTop (𝓝 z)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (R ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ Metric.closedBall (0 : Plane) R,
      a j + r j • planeToComplex x ∈ Metric.ball z ε := by
  have ha' := (Metric.tendsto_nhds.mp ha) (ε / 2) (by positivity)
  have hr' := (Metric.tendsto_nhds.mp hr) (ε / (2 * max 1 R)) (by positivity)
  filter_upwards [ha', hr'] with j haj hrj x hx
  rw [Metric.mem_ball, dist_eq_norm] at *
  rw [sub_zero, Real.norm_eq_abs] at hrj
  have hR : ‖x‖ ≤ max 1 R := (by simpa using hx : ‖x‖ ≤ R).trans (le_max_right _ _)
  have hval : |r j| * ‖x‖ < ε / 2 := by
    calc
      _ ≤ |r j| * max 1 R := mul_le_mul_of_nonneg_left hR (abs_nonneg _)
      _ < (ε / (2 * max 1 R)) * max 1 R :=
        mul_lt_mul_of_pos_right hrj (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      _ = ε / 2 := by field_simp
  calc
    _ = ‖(a j - z) + r j • planeToComplex x‖ := by congr 1; abel
    _ ≤ ‖a j - z‖ + |r j| * ‖x‖ := by
      simpa [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using
        (norm_add_le (a j - z) (r j • planeToComplex x))
    _ < ε := by linarith

private theorem laplacian_rescaled (U : Set ℂ) (hU : IsOpen U)
    (f : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f U) (a : ℂ) (r : ℝ) (x : Plane)
    (hx : a + r • planeToComplex x ∈ U) :
    Laplacian.laplacian (fun y : Plane ↦ f (a + r • planeToComplex y)) x =
      r ^ 2 * Laplacian.laplacian f (a + r • planeToComplex x) := by
  let V : Set ℂ := (fun z ↦ a + z) ⁻¹' U
  let L : Plane →L[ℝ] ℂ := r • planeToComplex.toContinuousLinearEquiv.toContinuousLinearMap
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hW : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hg : ContDiffOn ℝ ∞ (fun z ↦ f (a + z)) V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun _ hy ↦ hy)
  have hx' : L x ∈ V := hx
  have hcomp := L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hW.uniqueDiffOn
    (x := x) hx' (i := 2) (by simp)
  have hfg := hg.comp L.contDiff.contDiffOn (fun _ h ↦ h)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn
      (((hfg x hx').contDiffAt (hW.mem_nhds hx')).of_le (by simp)) hx',
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      (((hg (L x) hx').contDiffAt (hV.mem_nhds hx')).of_le (by simp)) hx',
    iteratedFDeriv_comp_add_left] at hcomp
  let B := (stdOrthonormalBasis ℝ Plane).map planeToComplex
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ Plane),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f B]
  change (∑ i, iteratedFDeriv ℝ 2 ((fun z ↦ f (a + z)) ∘ L) x
    ![stdOrthonormalBasis ℝ Plane i, stdOrthonormalBasis ℝ Plane i]) = _
  rw [hcomp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let T := iteratedFDeriv ℝ 2 f (a + r • planeToComplex x)
  have hvec : (fun j : Fin 2 ↦ L (![stdOrthonormalBasis ℝ Plane i,
      stdOrthonormalBasis ℝ Plane i] j)) = fun _ ↦ r • B i := by
    funext j
    fin_cases j <;> rfl
  have hdiag : (fun _ : Fin 2 ↦ B i) = ![B i, B i] := by
    funext j
    fin_cases j <;> rfl
  change T (fun j ↦ L (![stdOrthonormalBasis ℝ Plane i,
    stdOrthonormalBasis ℝ Plane i] j)) = r ^ 2 * T ![B i, B i]
  rw [hvec, T.map_smul_univ, hdiag]
  simp

/-- A sequence of wavelength charts around centers converging to `p`.
The rescaled metric factors are smooth and positive on the chart domains,
equal to one at the center and converge smoothly to one on each fixed disk.
The pulled-back eigenfunction solves the Euclidean equation with that factor. -/
theorem exists_wavelength_charts_with_laplacian (g : SmoothMetric M) {p : M} {centers : ℕ → M}
    (hcenters : Tendsto centers atTop (𝓝 p)) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) :
    ∃ (Φ : ℕ → PartialDiffeomorph model model Plane M ∞) (ρ : ℕ → Plane → ℝ),
      (∀ R : ℝ, ∀ᶠ j in atTop, Metric.closedBall 0 R ⊆ (Φ j).source) ∧
      (∀ᶠ j in atTop, Φ j 0 = centers j) ∧
      (∀ j, ρ j 0 = 1) ∧
      (∀ j, ContDiffOn ℝ ∞ (ρ j) (Φ j).source) ∧
      (∀ j x, 0 < ρ j x) ∧
      (∀ R : ℝ, TendstoUniformlyOn ρ (fun _ ↦ 1) atTop (Metric.closedBall 0 R)) ∧
      (∀ R : ℝ, ∀ k : ℕ, 0 < k →
        TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (ρ j)) (fun _ ↦ 0)
          atTop (Metric.closedBall 0 R)) ∧
      (∀ᶠ j in atTop, ∀ x ∈ (Φ j).source, ∀ v w : Plane,
        let D := mfderiv model model (Φ j) x
        let ι := (NormedSpace.fromTangentSpace x).symm
        g.inner (Φ j x) (D (ι v)) (D (ι w)) = (ρ j x / lam j) * inner ℝ v w) ∧
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ᶠ j in atTop, ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
        ∀ x ∈ (Φ j).source, Laplacian.laplacian (f ∘ Φ j) x =
          (ρ j x / lam j) * laplacian f (Φ j x) := by
  obtain ⟨c, σ, hp, hc, hc', hσ, hg⟩ := exists_isothermal_coordinates g p
  let a : ℕ → ℂ := c ∘ centers
  let r (j : ℕ) : ℝ := (Real.sqrt (max 1 (lam j)) * Real.exp (σ (a j)))⁻¹
  have hrpos (j) : 0 < r j := by
    apply inv_pos.mpr
    exact mul_pos (Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_left _ _))) (Real.exp_pos _)
  have ha : Tendsto a atTop (𝓝 (c p)) :=
    ((hc.continuousOn p hp).continuousAt (c.open_source.mem_nhds hp)).tendsto.comp hcenters
  have hσa : Tendsto (fun j ↦ σ (a j)) atTop (𝓝 (σ (c p))) :=
    ((hσ.continuousOn _ (c.map_source hp)).continuousAt
      (c.open_target.mem_nhds (c.map_source hp))).tendsto.comp ha
  have helam : ∀ᶠ j in atTop, 1 ≤ lam j := hlam.eventually_ge_atTop 1
  have hmax : Tendsto (fun j ↦ max 1 (lam j)) atTop atTop :=
    hlam.congr' (helam.mono fun j hj ↦ (max_eq_right hj).symm)
  have hsqrt := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hmax))
  have hexp : Tendsto (fun j ↦ (Real.exp (σ (a j)))⁻¹) atTop
      (𝓝 ((Real.exp (σ (c p)))⁻¹)) :=
    ((Real.continuous_exp.tendsto _).comp hσa).inv₀ (Real.exp_ne_zero _)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_inv_rev, mul_comm, zero_mul, Function.comp_def] using hsqrt.mul hexp
  let b (j : ℕ) (x : Plane) := a j + r j • planeToComplex x
  let Φ (j : ℕ) :=
    let e := affineDiffeomorph (a j) (r j) (hrpos j).ne'
    let d : PartialDiffeomorph model 𝓘(ℝ, ℂ) Plane ℂ ∞ :=
      { toPartialEquiv := e.toEquiv.toPartialEquiv
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := e.contMDiff.contMDiffOn
        contMDiffOn_invFun := e.symm.contMDiff.contMDiffOn }
    d.trans (inverseIsothermalChart c hc hc')
  let ρ (j : ℕ) (x : Plane) := Real.exp (2 * (σ (b j x) - σ (a j)))
  have hΦ (j) : (Φ j : Plane → M) = c.symm ∘ b j := rfl
  have hbc (j) : ContDiff ℝ ∞ (b j) :=
    contDiff_const.add (planeToComplex.toContinuousLinearEquiv.contDiff.const_smul (r j))
  have hrsq (j : ℕ) (hj : 1 ≤ lam j) :
      (r j) ^ 2 = (lam j * Real.exp (2 * σ (a j)))⁻¹ := by
    dsimp [r]
    rw [max_eq_right hj, inv_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hj),
      two_mul, Real.exp_add, pow_two]
  have hρ (j : ℕ) (x : Plane) :
      ρ j x = Real.exp (2 * σ (b j x)) / Real.exp (2 * σ (a j)) := by
    dsimp [ρ]
    rw [mul_sub, Real.exp_sub]
  refine ⟨Φ, ρ, ?_, ?_, ?_, ?_, fun j x ↦ Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · intro R
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hp))
    filter_upwards [eventually_image_small ha hr R ε hε] with j hj x hx
    exact ⟨mem_univ _, hball (hj x hx)⟩
  · filter_upwards [hcenters.eventually (c.open_source.mem_nhds hp)] with j hj
    rw [hΦ]
    simpa [b, a] using c.left_inv hj
  · intro j
    simp [ρ, b]
  · intro j
    have hmap : MapsTo (b j) (Φ j).source c.target := fun _ hx ↦ hx.2
    exact (contDiffOn_const.mul ((hσ.comp (hbc j).contDiffOn hmap).sub contDiffOn_const)).exp
  · intro R
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt (x := 0)) ε hε
    have hσcont := (hσ.continuousOn _ (c.map_source hp)).continuousAt
      (c.open_target.mem_nhds (c.map_source hp))
    obtain ⟨η, hη, hsmall⟩ := Metric.continuousAt_iff.mp hσcont (δ / 4) (by positivity)
    filter_upwards [eventually_image_small ha hr R η hη, Metric.tendsto_nhds.mp ha η hη] with j hbja haja x hx
    have h₁ := hsmall (hbja x hx)
    have h₂ := hsmall haja
    have h₃ : |2 * (σ (b j x) - σ (a j))| < δ := by
      rw [Real.dist_eq] at h₁ h₂
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_sub_le (σ (b j x)) (σ (c p)) (σ (a j)),
        abs_sub_comm (σ (c p)) (σ (a j))]
    simpa [ρ, Real.dist_eq, abs_sub_comm] using
      hd (by simpa [Real.dist_eq] using h₃)
  · intro R k hk
    let f : ℂ → ℝ := fun y ↦ Real.exp (2 * σ y)
    have hf : ContDiffOn ℝ ∞ f c.target := (contDiffOn_const.mul hσ).exp
    have hfAt := (hf _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))
    have hfinv : Tendsto (fun j ↦ (f (a j))⁻¹) atTop (𝓝 ((f (c p))⁻¹)) :=
      (hfAt.continuousAt.tendsto.comp ha).inv₀ (Real.exp_ne_zero _)
    have heq (j : ℕ) : ρ j = fun x ↦ (f (a j))⁻¹ * f (b j x) := by
      funext x
      simp [ρ, f, mul_sub, Real.exp_sub, div_eq_mul_inv, mul_comm]
    simpa only [heq, b] using
      (tendstoUniformlyOn_wavelength_jet planeToComplex c.open_target (c.map_source hp)
        hf hr hfinv (fun δ hδ ↦ eventually_image_small ha hr R δ hδ) k hk.ne')
  · filter_upwards [helam] with j hj x hx v w
    have hbx : b j x ∈ c.target := hx.2
    dsimp only
    rw [hΦ, mfderiv_rescaled_chart c hc' _ _ _ hbx,
      mfderiv_rescaled_chart c hc' _ _ _ hbx]
    have hg' := hg (b j x) hbx (r j • planeToComplex v) (r j • planeToComplex w)
    refine hg'.trans ?_
    rw [real_inner_smul_left, real_inner_smul_right, planeToComplex.inner_map_map]
    have hpj : 0 < lam j := zero_lt_one.trans_le hj
    rw [hρ, show r j * (r j * inner ℝ v w) = r j ^ 2 * inner ℝ v w by ring, hrsq j hj]
    field_simp [hpj.ne', Real.exp_ne_zero]
  · let metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    filter_upwards [helam] with j hj u hu x hx
    have hbx : b j x ∈ c.target := hx.2
    have hf : ContDiffOn ℝ ∞ (u ∘ c.symm) c.target :=
      (hu.comp_contMDiffOn hc').contDiffOn
    change Laplacian.laplacian (fun y ↦ (u ∘ c.symm) (a j + r j • planeToComplex y)) x = _
    rw [laplacian_rescaled c.target c.open_target _ hf _ _ _ hbx,
      laplacian_isothermal_pullback g c σ hc hc' hσ hg u hu hbx, hρ, hrsq j hj]
    field_simp [(zero_lt_one.trans_le hj).ne', Real.exp_ne_zero]
    rfl

/-- The rescaled eigenfunctions in the wavelength charts satisfy the equation in §6.1. -/
theorem wavelength_eigenfunction_equation (g : SmoothMetric M)
    (Φ : PartialDiffeomorph model model Plane M ∞) (ρ : Plane → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f → ∀ x ∈ Φ.source,
      Laplacian.laplacian (f ∘ Φ) x = (ρ x / lam) * laplacian f (Φ x)) →
    ∀ u : M → ℝ, IsEigenfunction u lam → ∀ s : ℝ, ∀ x ∈ Φ.source,
      -Laplacian.laplacian (fun y ↦ s * u (Φ y)) x = ρ x * (s * u (Φ x)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h u hu s x hx
  have hlocal := ((hu.1.comp_contMDiffOn Φ.contMDiffOn).contDiffOn x hx).contDiffAt
    (Φ.open_source.mem_nhds hx)
  change -Laplacian.laplacian (s • (u ∘ Φ)) x = _
  rw [InnerProductSpace.laplacian_smul s (hlocal.of_le (by simp)), h u hu.1 x hx]
  have hpde : laplacian u (Φ x) = -(lam * u (Φ x)) := by linarith [hu.2.2 (Φ x)]
  rw [hpde]
  change -(s * (ρ x / lam * -(lam * u (Φ x)))) = _
  field_simp

/-- Wavelength charts for the rescaled eigenfunction equation. -/
theorem exists_wavelength_charts (g : SmoothMetric M) {p : M} {centers : ℕ → M}
    (hcenters : Tendsto centers atTop (𝓝 p)) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) :
    ∃ (Φ : ℕ → PartialDiffeomorph model model Plane M ∞) (ρ : ℕ → Plane → ℝ),
      (∀ R : ℝ, ∀ᶠ j in atTop, Metric.closedBall 0 R ⊆ (Φ j).source) ∧
      (∀ᶠ j in atTop, Φ j 0 = centers j) ∧
      (∀ j, ρ j 0 = 1) ∧
      (∀ j, ContDiffOn ℝ ∞ (ρ j) (Φ j).source) ∧
      (∀ j x, 0 < ρ j x) ∧
      (∀ R : ℝ, TendstoUniformlyOn ρ (fun _ ↦ 1) atTop (Metric.closedBall 0 R)) ∧
      (∀ R : ℝ, ∀ k : ℕ, 0 < k →
        TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (ρ j)) (fun _ ↦ 0)
          atTop (Metric.closedBall 0 R)) ∧
      (∀ᶠ j in atTop, ∀ x ∈ (Φ j).source, ∀ v w : Plane,
        let D := mfderiv model model (Φ j) x
        let ι := (NormedSpace.fromTangentSpace x).symm
        g.inner (Φ j x) (D (ι v)) (D (ι w)) = (ρ j x / lam j) * inner ℝ v w) ∧
      letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      ∀ᶠ j in atTop, ∀ u : M → ℝ, IsEigenfunction u (lam j) → ∀ s : ℝ,
        ∀ x ∈ (Φ j).source,
          -Laplacian.laplacian (fun y ↦ s * u (Φ j y)) x = ρ j x * (s * u (Φ j x)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, ρ, hd, hc, h₀, hs, hp, hρ, hj, hg, hL⟩ :=
    exists_wavelength_charts_with_laplacian g hcenters hlam
  refine ⟨Φ, ρ, hd, hc, h₀, hs, hp, hρ, hj, hg, ?_⟩
  filter_upwards [hL, hlam.eventually_gt_atTop 0] with j h hpos
  exact wavelength_eigenfunction_equation g (Φ j) (ρ j) hpos.ne' h

end CriticalPoint
