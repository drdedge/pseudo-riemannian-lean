import PseudoRiemannian.Matter.EnergyConditions.PenroseMilneTrapRay

/-! # Exact maximal lifetime and adapted charts for both Milne normal families -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "X" => (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

variable {A : SplitAtlas X S} {C : TrapChart A}

namespace TrapChart.RayCharts

variable (D : C.RayCharts)
include D

theorem initial_eq (i : S) (a : S × Bool)
    (hi : C.normals.data.start a ∈ (A.coord i).source) :
    C.normals.data.initialVelocity i a = normal a.2 (C.patch i a.1 0) := by
  let N := C.normals.data
  let e := A.atlas.transition (N.index a) i
  let c := A.coord (N.index a) ∘ ray a
  have h0 : ray a 0 = N.start a := ray_zero a
  have hin : ray a 0 ∈ (A.coord (N.index a)).source := by rw [h0]; exact N.source a
  have hj : ray a 0 ∈ (A.coord i).source := by rw [h0]; exact hi
  have hx : c 0 ∈ e.overlap := A.overlap _ _ _ hin hj
  have he : DifferentiableAt ℝ e.toFun (c 0) :=
    (e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds hx)).differentiableAt (by norm_num)
  have hc : HasDerivAt c (N.vel a) 0 := (D.segment a zero_lt_one).2.1
  have hq : (A.coord i ∘ ray a) =ᶠ[𝓝 0] e.toFun ∘ c := by
    have hr := ray_continuousAt a zero_lt_one
    filter_upwards [hr ((A.coord _).open_source.mem_nhds hin),
      hr ((A.coord i).open_source.mem_nhds hj)] with r hr₁ hr₂
    exact (A.change _ _ _ hr₁ hr₂).symm
  have ht := ((he.hasFDerivAt.comp_hasDerivAt 0 hc).congr_of_eventuallyEq hq).unique
    (D.ray_deriv i a zero_lt_one)
  rw [show c 0 = A.coord (N.index a) (N.start a) by rw [← h0]; rfl] at ht
  exact ht

theorem continuousInitial : C.normals.data.ContinuousInitial := by
  refine ⟨embed_isEmbedding.continuous.comp continuous_fst, ?_⟩
  intro i
  have hp : ContinuousOn (fun a : S × Bool => C.patch i a.1)
      (C.normals.data.start ⁻¹' (A.coord i).source) :=
    (C.patch i).continuousOn.comp continuous_fst.continuousOn
      (fun a ha => (D.source i (embed a.1)).mp ha)
  have hn : Continuous (fun p : B × Bool => normal p.2 (p.1 0)) := by
    have hs : Continuous axialSign := continuous_of_discreteTopology
    apply continuous_pi
    intro j
    fin_cases j
    · exact Real.continuous_cosh.comp ((continuous_apply 0).comp continuous_fst)
    · exact hs.comp continuous_snd
    · exact (Real.continuous_sinh.comp ((continuous_apply 0).comp continuous_fst)).neg
    · exact continuous_const
  exact (hn.comp_continuousOn (hp.prodMk continuous_snd.continuousOn)).congr
    (fun a ha => D.initial_eq i a ha)

theorem agrees {a : S × Bool} {γ : ℝ → ℝ × X} {T r : ℝ}
    (h : C.normals.data.Segment a γ T) (hr : r ∈ Ico 0 1) (hrt : r ≤ T) :
    γ r = ray a r :=
  (h.restrict hrt).same_endpoint (D.segment a hr.2) hr.1

/-- A solution reaching affine time one would have zero remaining proper time,
which cannot happen at any point of the spacetime. -/
theorem lifetime_lt_one {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
    (h : C.normals.data.Segment a γ T) : T < 1 := by
  by_contra! ht
  have he : (fun r => Real.exp (-(γ r).1)) =ᶠ[𝓝[<] (1 : ℝ)] fun r => 1-r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with r hr hu
    have h₁ : r < 1 := hr
    have h₀ : 0 < r := hu
    rw [D.agrees h ⟨h₀.le,h₁⟩ (h₁.le.trans ht)]
    simp [ray, Real.exp_log (sub_pos.mpr h₁)]
  have hc : ContinuousAt (fun r => Real.exp (-(γ r).1)) 1 :=
    (h.2.2 1 ⟨zero_le_one, ht⟩).1.fst.neg.rexp
  have hd : ContinuousAt (fun r : ℝ => 1-r) 1 := by fun_prop
  have hz : Real.exp (-(γ 1).1) = 1-1 := tendsto_nhds_unique
    (hc.continuousWithinAt (s := Iio 1)).tendsto
    ((hd.continuousWithinAt (s := Iio 1)).tendsto.congr' he.symm)
  exact (Real.exp_pos _).ne' (hz.trans (sub_self _))

theorem lifetime_iff (a : S × Bool) (T : ℝ) :
    (a,T) ∈ C.normals.data.flowDomain ↔ T ∈ Ico 0 1 :=
  ⟨fun ⟨ht,_,h⟩ => ⟨ht,D.lifetime_lt_one h⟩, fun h => ⟨h.1,_,D.segment a h.2⟩⟩

end TrapChart.RayCharts
end
end PseudoRiemannian.Penrose.Milne
