module

public import CriticalPoint.Asymptotics.WavelengthPolynomialGrowth
public import CriticalPoint.Asymptotics.WavelengthSublevel
public import CriticalPoint.Asymptotics.PlanarDilationGradientBounds
public import CriticalPoint.Asymptotics.PlanarDilationScalarCompactness
public import CriticalPoint.Analysis.UnitMeanLpBound
public import CriticalPoint.Analysis.L1L6Interpolation

/-! Local sixth moments of the normalized dilations in Proposition 6.7. -/

public section
open Filter MeasureTheory Metric Set Real
open scoped ENNReal ContDiff Topology Manifold

namespace CriticalPoint

/-- Transport the disk estimate for positive regularizations through the planar
isometry, then pass to the singular logarithm by Fatou's lemma. -/
theorem dilation_scalar_six_of_regularized {E : ℂ → ℝ} (hE : Continuous E)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {r R B : ℝ} (hR : 0 < R)
    (hp : ∀ᵐ z ∂volume.restrict (ball 0 r), 0 < E (R • z))
    (hmean : Tendsto (fun n : ℕ ↦ diskMean (fun z ↦ log (E z + 1/((n:ℝ)+1))) R)
      atTop (𝓝 (diskMean (fun z ↦ log (E z)) R)))
    (hb : ∀ ε > 0, let v := fun x : Plane ↦ log (E (R • J x) + ε)
      eLpNorm (fun x ↦ v x - ⨍ y in ball 0 1, v y) 6
        (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal B) :
    let v := fun z ↦ log (E (R • z)) - diskMean (fun z ↦ log (E z)) R
    MemLp v 6 (volume.restrict (ball 0 r)) ∧
      eLpNorm v 6 (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal B := by
  intro v
  let f (ε : ℝ) (z : ℂ) := log (E z + ε)
  let F (ε : ℝ) (z : ℂ) := f ε (R • z) - diskMean (f ε) R
  let μ (t : ℝ) := volume.restrict (ball (0 : ℂ) t)
  let ν (t : ℝ) := volume.restrict (ball (0 : Plane) t)
  have hmp (t : ℝ) : MeasurePreserving J (ν t) (μ t) := by
    have hpre : J ⁻¹' ball (0 : ℂ) t = ball (0 : Plane) t := by ext; simp [mem_ball]
    dsimp only [ν,μ]
    rw [← hpre]
    exact J.measurePreserving.restrict_preimage measurableSet_ball
  have hav (ε : ℝ) : (⨍ y in ball (0 : Plane) 1, f ε (R • J y)) = diskMean (f ε) R := by
    rw [← unit_average_dilated_eq_diskMean _ hR]
    have hmass : (ν 1).real univ = (μ 1).real univ := by
      unfold Measure.real
      rw [← (hmp 1).map_eq, Measure.map_apply J.continuous.measurable .univ, preimage_univ]
    change (⨍ y, f ε (R • J y) ∂ν 1) = ⨍ y, f ε (R • y) ∂μ 1
    rw [average_eq, average_eq, hmass]
    rw [(hmp 1).integral_comp J.toMeasurableEquiv.measurableEmbedding (fun z ↦ f ε (R • z))]
  have hFm (ε : ℝ) : Measurable (F ε) :=
    (((hE.measurable.add measurable_const).log.comp (continuous_const_smul R).measurable).sub
      measurable_const)
  have hureg (ε : ℝ) (he : 0 < ε) : eLpNorm (F ε) 6 (μ r) ≤ ENNReal.ofReal B := by
    rw [← eLpNorm_comp_measurePreserving (hFm ε).aestronglyMeasurable (hmp r)]
    change eLpNorm (fun y : Plane ↦ f ε (R • J y) - diskMean (f ε) R) 6 _ ≤ _
    rw [← hav]
    exact hb ε he
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have hm : Measurable v := ((hE.measurable.comp (continuous_const_smul R).measurable).log.sub
    measurable_const)
  have hlim : ∀ᵐ z ∂μ r, Tendsto (fun n ↦ F (e n) z) atTop (𝓝 (v z)) := by
    filter_upwards [hp] with z hz
    have h : Tendsto (fun n ↦ E (R • z) + e n) atTop (𝓝 (E (R • z))) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := E (R • z))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h.log hz.ne').sub hmean
  have h := Lp.eLpNorm_le_of_ae_tendsto
    (.of_forall fun n : ℕ ↦ hureg (e n) (by dsimp [e]; positivity))
    (fun n ↦ (hFm (e n)).aestronglyMeasurable) hm.aestronglyMeasurable hlim
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

/-- The locally finite energy zero set has measure zero even after dilation. -/
theorem ae_pos_helmholtzEnergy_dilated {U : ℂ → ℝ}
    (hfin : ∀ t : ℝ, ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 t).Finite)
    {R : ℝ} (hR : 0 < R) : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U (R • z) := by
  refine (Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hR.ne').ae
    (show ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z from ?_)
  have hall (n : ℕ) : ∀ᵐ z ∂volume, z ∈ ball (0 : ℂ) (n:ℝ) → 0 < helmholtzEnergy U z :=
    (ae_restrict_iff' measurableSet_ball).mp (positive_ae_of_finite_energy_zeros hfin n)
  filter_upwards [ae_all_iff.mpr hall] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact hz n (by simpa [mem_ball] using hn)

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K)

include hφ hU hu hj in
/-- The normalized log energies of all positive dilations have uniformly
bounded sixth moments on each fixed disk. -/
theorem complex_dilation_scalar_six
    (hfin : ∀ t : ℝ, ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 t).Finite)
    (r : ℝ) (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ R > (0 : ℝ),
      let v := fun z ↦ log (helmholtzEnergy U (R • z)) - diskMean (fun z ↦ log (helmholtzEnergy U z)) R
      MemLp v 6 (volume.restrict (ball 0 r)) ∧
        eLpNorm v 6 (volume.restrict (ball 0 r)) ≤ ENNReal.ofReal B := by
  let E := helmholtzEnergy U
  have hE : Continuous E := (hU.continuous.pow 2).add ((hU.continuous_fderiv (by simp)).norm.pow 2)
  have heq : (U ∘ J) ∘ J.symm = U := by ext z; simp
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
  obtain ⟨K,C,hK,hsub,_,hB⟩ := s.planar_regularized_dilation_six_square
    (U := U ∘ J) hφ (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) (max r 1) (hr.trans_le (le_max_left ..))
  have hEJ (x : Plane) (R : ℝ) :
      (U ∘ J) (R • x)^2 + ‖fderiv ℝ (U ∘ J) (R • x)‖^2 = E (R • J x) := by
    rw [norm_fderiv_in_complex_coordinates]
    simp only [E, helmholtzEnergy, Function.comp_apply, J.map_smul]
  simp only [hEJ] at hB
  obtain ⟨B,hre⟩ := exists_unit_mean_L6_bound (le_max_right r 1) hK hsub C
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), fun R hR ↦ ?_⟩
  have hm := (s.wavelength_regularized_log_mean_tendsto (U := U ∘ J) hφ
    (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm hR
    (heq.symm ▸ positive_ae_of_finite_energy_zeros hfin R)).2
  rw [heq] at hm
  apply dilation_scalar_six_of_regularized hE J hR
    (ae_restrict_of_ae (ae_pos_helmholtzEnergy_dilated hfin hR)) hm
  intro ε hε f
  have hpos (z : ℂ) : 0 ≤ E z := by dsimp [E, helmholtzEnergy]; positivity
  have hf : Continuous f := ((hE.comp (J.continuous.const_smul R)).add continuous_const).log
    (fun x ↦ (add_pos_of_nonneg_of_pos (hpos (R • J x)) hε).ne')
  have hfK : MemLp f 6 (volume.restrict K) := by
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable a
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ ha x hx)
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (le_max_left r 1))
    le_rfl)).trans ((hre f hfK (hB R hR ε hε)).trans (ENNReal.ofReal_le_ofReal (le_max_right ..)))

include hφ hU hu hj in
/-- A single subsequence on all disks gives both convergences needed to pass the
weak projection equations to the limit in Proposition 6.8. -/
theorem complex_dilation_scalar_compactness
    (hfin : ∀ t : ℝ, ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 t).Finite)
    (R : ℕ → ℝ) (hpos : ∀ j, 0 < R j) (hTop : Tendsto R atTop atTop) :
    let v := fun z ↦ log (helmholtzEnergy U z)
    let V := fun j z ↦ v (R j • z) - diskMean v (R j)
    ∃ (k : ℕ → ℕ) (w : ℂ → ℝ), StrictMono k ∧ ∀ r > (0 : ℝ),
      let μ := volume.restrict (ball (0 : ℂ) r)
      Integrable w μ ∧ MemLp w 6 μ ∧
        Tendsto (fun j ↦ eLpNorm (V (k j) - w) 1 μ) atTop (𝓝 0) ∧
        Tendsto (fun j ↦ eLpNorm (V (k j) - w) 3 μ) atTop (𝓝 0) := by
  intro v V
  have heq : (U ∘ J) ∘ J.symm = U := by ext z; simp
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
  have hcomp := s.planar_dilation_scalar_compactness (U := U ∘ J) hφ
    (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm R hTop
  rw [heq] at hcomp
  obtain ⟨k,w,hk,hw⟩ := hcomp
  refine ⟨k,w,hk,fun r hr ↦ ?_⟩
  obtain ⟨B,_,hB⟩ := s.complex_dilation_scalar_six hφ J hU hu hj hfin r hr
  obtain ⟨hi,h₁⟩ := hw r hr
  obtain ⟨h₆,_,h₃⟩ := memLp_six_and_tendsto_three_of_tendsto_one
    (wSeq := fun n ↦ V (k n)) (memLp_one_iff_integrable.mpr hi) (fun n ↦ (hB _ (hpos (k n))).1)
    ENNReal.ofReal_lt_top (fun n ↦ (hB _ (hpos (k n))).2) h₁
  exact ⟨hi,h₆,h₁,h₃⟩

end SphereWavelengthSequence
end CriticalPoint
