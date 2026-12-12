import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalTimeRow
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalMetric
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalFrame

/-! # Time orientation for a regular chart -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {A : SpacetimeAtlas M ι}
  (D : A.RegularChart) (W : A.TimelikeField)

/-- The observer and a column of the forward Jacobian transform by the
same isometry, so the time row is independent of the old coordinates. -/
theorem timeRow_eq {i j : ι} {y : V} (hy : y ∈ D.e.source)
    (hi : D.e y ∈ (A.coord i).source) (hj : D.e y ∈ (A.coord j).source)
    (μ : Fin 4) : D.timeRow W i y μ = D.timeRow W j y μ := by
  have hJ : jacobian (A.coord j ∘ D.e) y *ᵥ Pi.single μ 1 =
      A.tangentChange i j (D.e y) (jacobian (A.coord i ∘ D.e) y *ᵥ Pi.single μ 1) := by
    rw [D.change_jacobian hy hi hj, ← Matrix.mulVec_mulVec]
    rfl
  simp only [timeRow, hJ, ← W.change i j (D.e y) hi hj, A.tangentChange_inner hi hj]

private theorem time_matrix (H : D.ChartMetric) (y : V) :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ, y ∈ H.g.domain →
      C.det ≠ 0 ∧ (∀ μ ν, H.g.val y μ ν =
        ∑ a, sigDiag 3 (-1) a * C a μ * C a ν) ∧
      ∀ i, D.e y ∈ (A.coord i).source → ∀ μ, C 0 μ = D.timeRow W i y μ := by
  by_cases hy : y ∈ H.g.domain
  · obtain ⟨i,hi⟩ := A.cover (D.e y)
    have h : y ∈ D.e.source := H.domain ▸ hy
    have hx := A.coord_mem_domain hi
    obtain ⟨ht,hf⟩ := W.future i _ hx
    obtain ⟨C,hd,hm,hr⟩ := exists_observer_coframe (A.coframe i) hx ht hf
      (jacobian (A.coord i ∘ D.e) y) (D.forward i y h hi).2
    refine ⟨C,fun _ => ⟨hd,?_,fun j hj μ => (hr μ).trans (D.timeRow_eq W h hi hj μ)⟩⟩
    rw [H.iso i y h hi]
    exact hm
  · exact ⟨0,fun h => (hy h).elim⟩

/-- A future timelike field determines a continuous time row. No spatial
ordering of frames on the chart is required. -/
theorem exists_chartTime (H : D.ChartMetric) (W : A.TimelikeField) :
    Nonempty (D.ChartTime H) := by
  choose C hc using D.time_matrix W H
  exact D.chartTime_of_rows W H C (fun y hy => (hc y hy).1)
    (fun y hy => (hc y hy).2.1) (fun y hy => (hc y hy).2.2)

end PseudoRiemannian.Penrose.SpacetimeAtlas.RegularChart
