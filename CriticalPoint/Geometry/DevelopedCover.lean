module

public import CriticalPoint.Defs
public import Mathlib.Topology.Covering.Basic
import Mathlib.Tactic

/-! Global covering property of the Euclidean development in §5.4. -/

@[expose] public section
open Set Function Metric
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M]

/-- A developed map gives Euclidean coordinates on each chart disk of radius
at most `R` centered at the image of a lift. -/
def DevelopsEuclideanDisks (A : Set (OpenPartialHomeomorph M Plane))
    (R : ℝ) (p : Plane → M) : Prop :=
  ∀ c ∈ A, ∀ y : Plane, p y ∈ c.source → ∀ s : ℝ, 0 < s → s ≤ R →
    ball (c (p y)) s ⊆ c.target →
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, ∀ u ∈ ball 0 s, p (y + u) = c.symm (c (p y) + L u)

private theorem disk_bijOn {p : Plane → M} {c : OpenPartialHomeomorph M Plane}
    {y : Plane} {s : ℝ} (hsub : ball (c (p y)) s ⊆ c.target)
    (L : Plane ≃ₗᵢ[ℝ] Plane)
    (hL : ∀ u ∈ ball 0 s, p (y + u) = c.symm (c (p y) + L u)) :
    BijOn p (ball y s) (c.source ∩ c ⁻¹' ball (c (p y)) s) := by
  have hval (x : Plane) (hx : x ∈ ball y s) :
      p x = c.symm (c (p y) + L (x - y)) := by
    simpa using hL (x - y) (by simpa [mem_ball, dist_eq_norm] using hx)
  have hball (x : Plane) (hx : x ∈ ball y s) :
      c (p y) + L (x - y) ∈ ball (c (p y)) s := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, L.norm_map]
    exact (mem_ball.mp hx : dist x y < s)
  refine ⟨fun x hx ↦ ?_, fun x hx z hz he ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hval x hx]
    refine ⟨c.map_target (hsub (hball _ hx)), ?_⟩
    change c (c.symm _) ∈ ball _ _
    rw [c.right_inv (hsub (hball _ hx))]
    exact hball _ hx
  · have h := congrArg c he
    rw [hval x hx, hval z hz, c.right_inv (hsub (hball x hx)),
      c.right_inv (hsub (hball z hz))] at h
    exact sub_left_inj.mp (L.injective (add_left_cancel h))
  · let u := L.symm (c x - c (p y))
    have hu : u ∈ ball 0 s := by
      rw [mem_ball, dist_zero_right, show u = L.symm (c x - c (p y)) from rfl,
        L.symm.norm_map]
      exact (mem_ball.mp hx.2 : dist (c x) (c (p y)) < s)
    refine ⟨y + u, by simpa [mem_ball, dist_eq_norm] using hu, ?_⟩
    rw [hL u hu]
    simpa [u] using c.left_inv hx.1

/-- Development of chart disks up to a fixed positive radius covers every
point of a connected base and is a covering map. -/
theorem covering_of_developsEuclideanDisks [PreconnectedSpace M]
    (A : Set (OpenPartialHomeomorph M Plane)) (hA : ∀ x : M, ∃ c ∈ A, x ∈ c.source)
    {R : ℝ} (hR : 0 < R) (p : Plane → M) (hp : DevelopsEuclideanDisks A R p) :
    Surjective p ∧ IsCoveringMap p := by
  classical
  have uniformDisk (x : M) : ∃ c ∈ A, x ∈ c.source ∧ ∃ t : ℝ, 0 < t ∧
      4*t ≤ R ∧ ball (c x) (4*t) ⊆ c.target := by
    obtain ⟨c, hc, hx⟩ := hA x
    obtain ⟨s, hs, hsub⟩ := isOpen_iff.mp c.open_target (c x) (c.map_source hx)
    refine ⟨c, hc, hx, min R s / 4, by positivity, ?_, ?_⟩
    · linarith [min_le_left R s]
    · apply Subset.trans (ball_subset_ball ?_) hsub
      linarith [min_le_right R s]
  have localData (y : Plane) : ∃ c : OpenPartialHomeomorph M Plane, ∃ s : ℝ, 0 < s ∧
      ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
        p y ∈ c.source ∧ ∀ u ∈ ball 0 s, p (y + u) = c.symm (c (p y) + L u) := by
    obtain ⟨c, hc, hx, t, ht, hR', hsub⟩ := uniformDisk (p y)
    obtain ⟨L, hL⟩ := hp c hc y hx (4*t) (by positivity) hR' hsub
    exact ⟨c, 4*t, by positivity, L, hx, hL⟩
  have cont : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨c,s, hs,L,hy,hL⟩ := localData y
    have h := c.continuousAt_symm (c.map_source hy)
    have hinner : Continuous (fun x : Plane ↦ c (p y) + L (x - y)) :=
      continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
    have he : c (p y) + L (y - y) = c (p y) := by simp
    apply (h.comp_of_eq hinner.continuousAt he).congr
    filter_upwards [ball_mem_nhds y hs] with x hx
    simpa using (hL (x - y) (by simpa [mem_ball, dist_eq_norm] using hx)).symm
  have op : IsOpenMap p := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc, hx, t, ht, hR', hsub⟩ := uniformDisk (p y)
    obtain ⟨s, hs, hUs⟩ := isOpen_iff.mp hU _ hy
    let a := min t s
    have ha : 0 < a := lt_min ht hs
    have ha' : a ≤ 4*t := by dsimp [a]; linarith [min_le_left t s]
    have hb := (ball_subset_ball (x := c (p y)) ha').trans hsub
    obtain ⟨L, hL⟩ := hp c hc y hx a ha (ha'.trans hR') hb
    apply Filter.mem_of_superset ((c.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hx, mem_ball_self ha⟩)
    exact Subset.trans (disk_bijOn hb L hL).surjOn
      (image_mono ((ball_subset_ball (min_le_right t s)).trans hUs))
  have sections (x : M) : ∃ c : OpenPartialHomeomorph M Plane, ∃ t : ℝ, 0 < t ∧
      x ∈ c.source ∧
      (∀ y : Plane, p y = x → ∀ a : ℝ, 0 < a → a ≤ 4*t →
        BijOn p (ball y a) (c.source ∩ c ⁻¹' ball (c x) a)) ∧
      ∀ z : Plane, p z ∈ c.source ∩ c ⁻¹' ball (c x) t →
        ∃ y ∈ ball z t, p y = x := by
    obtain ⟨c,hc,hx,t,ht,hR',hsub⟩ := uniformDisk x
    refine ⟨c,t,ht,hx,?_,?_⟩
    · rintro y rfl a ha ha'
      have hb := (ball_subset_ball (x := c (p y)) ha').trans hsub
      obtain ⟨L, hL⟩ := hp c hc y hx a ha (ha'.trans hR') hb
      exact disk_bijOn hb L hL
    · intro z hz
      have hball : c (p z) ∈ ball (c x) t := hz.2
      have hb : ball (c (p z)) t ⊆ c.target := by
        intro b hb
        apply hsub
        rw [mem_ball] at hb hball ⊢
        linarith [dist_triangle b (c (p z)) (c x)]
      obtain ⟨L, hL⟩ := hp c hc z hz.1 t ht (by linarith) hb
      apply (disk_bijOn hb L hL).surjOn
      exact ⟨hx, mem_ball'.mpr hball⟩
  have hclosed : IsClosed (range p) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨c,t,ht,hx',_,hlift⟩ := sections x
    apply Filter.mem_of_superset ((c.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hx',mem_ball_self ht⟩)
    rintro _ h ⟨z,rfl⟩
    obtain ⟨y,_,hy⟩ := hlift z h
    exact hx ⟨y,hy⟩
  have honto : Surjective p := range_eq_univ.mp
    ((show IsClopen (range p) from ⟨hclosed,op.isOpen_range⟩).eq_univ (range_nonempty p))
  refine ⟨honto, fun x ↦ ?_⟩
  obtain ⟨c,t,ht,hx,hbij,hlift⟩ := sections x
  let V := c.source ∩ c ⁻¹' ball (c x) t
  let F := p ⁻¹' {x}
  let U (i : F) := ball (i : Plane) t
  have hi (i : F) : p i = x := i.property
  have hV : IsOpen V := c.isOpen_inter_preimage isOpen_ball
  have hU (i : F) := hbij i (hi i) t ht (by linarith)
  have disj : Pairwise (Disjoint on U) := by
    intro i j hij
    rw [Function.onFun, disjoint_left]
    intro z hzi hzj
    have hji : (j : Plane) ∈ ball (i : Plane) (4*t) := by
      change dist z i < t at hzi
      change dist z j < t at hzj
      rw [mem_ball]
      linarith [dist_triangle_left (j : Plane) (i : Plane) z]
    apply hij
    exact Subtype.ext ((hbij i (hi i) (4*t) (by positivity) le_rfl).injOn
      (mem_ball_self (by positivity)) hji ((hi i).trans (hi j).symm))
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  have : Nonempty F := ⟨⟨(honto x).choose,(honto x).choose_spec⟩⟩
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F)
  refine IsEvenlyCovered.of_trivialization (t := hV.trivializationDiscrete U V
    (fun i W hW ↦ ⟨fun h ↦ (h.preimage cont).inter isOpen_ball, fun h ↦ ?_⟩)
    (fun i ↦ (hU i).injOn) (fun i ↦ (hU i).surjOn) disj ?_) ?_
  · have heq : p '' (p ⁻¹' W ∩ U i) = W := by
      apply Subset.antisymm
      · rintro _ ⟨_, h, rfl⟩
        exact h.1
      intro w hw
      obtain ⟨v,hv,hvw⟩ := (hU i).surjOn (hW hw)
      exact ⟨v,⟨show p v ∈ W from hvw.symm ▸ hw,hv⟩,hvw⟩
    exact heq ▸ op _ h
  · intro z hz
    obtain ⟨y,hy,hpy⟩ := hlift z hz
    exact mem_iUnion_of_mem (⟨y,hpy⟩ : F) (mem_ball'.mpr hy)
  · exact ⟨hx,mem_ball_self ht⟩

end CriticalPoint
