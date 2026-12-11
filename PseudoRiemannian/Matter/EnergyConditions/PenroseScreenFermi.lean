import PseudoRiemannian.Matter.EnergyConditions.PenroseFermi
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreenIndex

/-!
# Tidal comparison from adapted coordinates
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {D : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ} (F : D.Fermi a γ T)

local notation "V" => (Fin 4 → ℝ)

theorem tidal_continuous (g : MetricField 4) (hg : g.IsSmooth 2)
    (x k e f : V) (hs : ∀ t ∈ Icc 0 T, x + t • k ∈ g.domain) :
    ContinuousOn (fun t => g.screenTidal (x + t • k) k e f) (Icc 0 T) := by
  intro t ht
  have hc : ContinuousAt (fun s : ℝ => x + s • k) t :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hx := g.isOpen_domain.mem_nhds (hs t ht)
  have hR : g.IsSmooth (0 + 2) := by simpa using hg
  have hcv (μ ν : Fin 4) : ContinuousAt (fun s : ℝ => g.val (x + s • k) μ ν) t :=
    ((hg μ ν).continuousOn.continuousAt hx).comp (f := fun s : ℝ => x + s • k) hc
  have hcr (μ ν α β : Fin 4) : ContinuousAt (fun s : ℝ => g.riemann μ ν α β (x + s • k)) t :=
    ((g.contDiffOn_riemann (k := 0) hR μ ν α β).continuousOn.continuousAt hx).comp (f := fun s : ℝ => x + s • k) hc
  apply ContinuousAt.continuousWithinAt
  unfold MetricField.screenTidal MetricField.inner MetricField.jacobiVector MetricField.curvatureOp
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ => ?_
  refine Tendsto.mul ((hcv μ ν).mul ?_) tendsto_const_nhds
  refine tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ =>
    tendsto_finsetSum _ fun σ _ => ?_
  exact (((hcr μ α β σ).mul continuousAt_const).mul continuousAt_const).mul continuousAt_const

private theorem screen_at (h : D.data.Segment a γ T) (hT : 0 < T)
    (t : ℝ) (ht : t ∈ Icc 0 T) : A.TidalAt γ t (fun j => F.tidal j t) := by
  have hc := ((h.2.2 t ht).2 F.i (F.inside t ht)).1.differentiableAt (by norm_num)
  have hd : HasDerivAt (fun u : ℝ => F.x + u • F.k) F.k t := by
    have h₁ := ((hasDerivAt_id' t).smul_const F.k).const_add F.x
    rw [one_smul] at h₁
    exact h₁
  have hv : deriv (A.coord F.i ∘ γ) t = F.k :=
    (uniqueDiffOn_Icc hT t ht).eq_deriv _ hc.hasDerivAt.hasDerivWithinAt
      (hd.hasDerivWithinAt.congr F.straight (F.straight _ ht))
  let g := A.atlas.chart F.i
  have hx : F.x ∈ g.domain := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have h' := (A.coord F.i).map_source (F.inside 0 h0)
    rw [A.target, F.straight _ h0, zero_smul, add_zero] at h'
    exact h'
  have hinner (u v : V) : g.inner (F.x + t • F.k) u v = g.inner F.x u v := by
    unfold MetricField.inner
    simp only [g, (F.flat t ht).self_of_nhds.1]
  refine ⟨F.i,F.n,F.E,F.inside _ ht,?_⟩
  dsimp only
  rw [F.straight _ ht, hv]
  refine ⟨(hinner _ _).trans F.dual, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · exact ((hinner _ _).trans ((g.inner_symm hx _ _).trans F.pairing)).trans_ne one_ne_zero
  · exact fun j => (hinner _ _).trans ((g.inner_symm hx _ _).trans (F.perp j))
  · exact fun j => (hinner _ _).trans ((g.inner_symm hx _ _).trans (F.perp_dual j))
  · exact fun j l => (hinner _ _).trans (F.ortho j l)

/-- An adapted chart gives both screen curvatures and the appropriate
longitudinal primitives on a positive-length null segment. -/
theorem screenWitness (h : D.data.Segment a γ T) (hT : 0 < T) :
    D.ScreenWitness a γ T F.tidal F.primitive where
  tidal_cont j := tidal_continuous (A.atlas.chart F.i) (A.atlas.smooth_chart F.i)
    F.x F.k (F.E j) (F.E j) (by
      intro t ht
      rw [← F.straight t ht, ← A.target]
      exact (A.coord F.i).map_source (F.inside t ht))
  primitive_reg j := ((contDiff_const.sub (contDiff_id.div_const T)).mul
    contDiff_const).mul contDiff_const
  tidal_at := F.screen_at h hT
  start := by
    simp only [primitive, zero_div, sub_zero, one_mul]
    rw [← Finset.mul_sum, F.trace_eq, mul_neg, mul_comm]
  finish j := by simp [primitive, div_self hT.ne']

end PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi
