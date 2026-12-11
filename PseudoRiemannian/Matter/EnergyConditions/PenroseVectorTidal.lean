import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorScreen

/-! # The parallel screen tidal matrix along a compact null segment -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}


namespace Surface.InitialNormals.Fermi

variable {I : L.InitialNormals} {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
  (F : I.Fermi a γ T)

theorem tidal_on : TidalOn F.tidalMatrix T := by
  have hx (t) (ht : t ∈ Icc 0 T) : F.x + t • F.k ∈ (A.atlas.chart F.i).domain := by
    rw [← F.straight t ht, ← A.target]
    exact (A.coord F.i).map_source (F.inside t ht)
  constructor
  · intro i j
    exact tidal_continuous (A.atlas.chart F.i) (A.atlas.smooth_chart F.i)
      F.x F.k (F.E i) (F.E j) hx
  · intro t ht
    exact Matrix.ext fun i j => (A.atlas.chart F.i).screenTidal_symm
      (hx t ht) (A.atlas.smooth_chart F.i) F.k (F.E j) (F.E i)

theorem trace_nonneg (h : I.data.Segment a γ T) (hT : 0 < T) (hn : A.NullConvergence) :
    ∀ t ∈ Ico 0 T, 0 ≤ F.tidalMatrix t 0 0 + F.tidalMatrix t 1 1 := by
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
  have he := h.tidal_trace ht' ((F.screenWitness h hT).tidal_at t ht')
  rw [Fin.sum_univ_two] at he
  change 0 ≤ F.tidal 0 t + F.tidal 1 t
  rw [he]
  exact h.ricciAlong_nonneg hn ht'

end Surface.InitialNormals.Fermi
end PseudoRiemannian.Penrose
