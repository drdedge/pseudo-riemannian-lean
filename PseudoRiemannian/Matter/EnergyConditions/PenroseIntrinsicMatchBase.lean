import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicPair
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleCovariance
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeSmooth

/-! # Tangent transport and matching continuous pairs -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Filter
open scoped Topology Matrix

local notation "V" => (Fin 4 → ℝ)

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)
  {S : Type*} [TopologicalSpace S] {i j k : ι}

theorem tangentChange_eq_fderiv {p : M}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source) (v : V) :
    A.tangentChange i j p v =
      fderiv ℝ (A.atlas.transition i j).toFun (A.coord i p) v := by
  let e := A.atlas.transition i j
  have hd := (e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds
    (A.overlap i j p hi hj))).differentiableAt (by norm_num)
  unfold tangentChange
  rw [tube_jacobian hd, LinearMap.toMatrix'_mulVec]
  rfl

theorem continuousAt_tangentChange {p : S → M} {w : S → V} {x : S}
    (hi : p x ∈ (A.coord i).source) (hj : p x ∈ (A.coord j).source)
    (hp : ContinuousAt p x) (hw : ContinuousAt w x) :
    ContinuousAt (fun y => A.tangentChange i j (p y) (w y)) x := by
  let e := A.atlas.transition i j
  have hd := (e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds
    (A.overlap i j _ hi hj))).continuousAt_fderiv (by norm_num)
  have hc := (hd.comp (f := A.coord i ∘ p) (((A.coord i).continuousAt hi).comp hp)).clm_apply hw
  apply hc.congr
  filter_upwards [hp ((A.coord i).open_source.mem_nhds hi),
    hp ((A.coord j).open_source.mem_nhds hj)] with y hy hz
  exact (A.tangentChange_eq_fderiv hy hz (w y)).symm

theorem tangentChange_comp {p : M} (hi : p ∈ (A.coord i).source)
    (hj : p ∈ (A.coord j).source) (hk : p ∈ (A.coord k).source) (v : V) :
    A.tangentChange j k p (A.tangentChange i j p v) = A.tangentChange i k p v := by
  change A.tangentJacobian j k p *ᵥ (A.tangentJacobian i j p *ᵥ v) = _
  rw [Matrix.mulVec_mulVec, A.tangentJacobian_comp hi hj hk]
  rfl

theorem fderiv_tangentChange_comp {p : M} (hi : p ∈ (A.coord i).source)
    (hj : p ∈ (A.coord j).source) (hk : p ∈ (A.coord k).source) (v : V) :
    fderiv ℝ (A.atlas.transition j k).toFun (A.coord j p) (A.tangentChange i j p v) =
      A.tangentChange i k p v := by
  rw [← A.tangentChange_eq_fderiv hj hk, A.tangentChange_comp hi hj hk]

theorem tangentChange_inverse {p : M} (hi : p ∈ (A.coord i).source)
    (hj : p ∈ (A.coord j).source) (v : V) :
    A.tangentChange j i p (A.tangentChange i j p v) = v := by
  rw [A.tangentChange_comp hi hj hi]
  change A.tangentJacobian i i p *ᵥ v = v
  rw [A.tangentJacobian_self hi, Matrix.one_mulVec]

/-- The two sheet choices forced by continuity form a permutation at the base point. -/
theorem match_continuous_pair {u : S} {a c : Bool → S → V}
    (ha : ∀ b, ContinuousAt (a b) u) (hc : ∀ b, ContinuousAt (c b) u)
    (h₁ : Function.Injective (fun b => a b u)) (h₂ : Function.Injective (fun b => c b u))
    (h : ∀ᶠ y in 𝓝 u, ∀ b, ∃ d, a d y = c b y) :
    ∃ σ : Equiv.Perm Bool, ∀ b, c b =ᶠ[𝓝 u] a (σ b) := by
  have hex (b : Bool) : ∃ d, c b =ᶠ[𝓝 u] a d := by
    have hd : a false u ≠ a true u := h₁.ne (by decide)
    have hp : ∀ᶠ y in 𝓝 u, c b y = a false y ∨ c b y = a true y := by
      filter_upwards [h] with y hy
      obtain ⟨d, he⟩ := hy b
      cases d
      · exact Or.inl he.symm
      · exact Or.inr he.symm
    rcases eventually_matching_sheet (ha false) (ha true) (hc b) hd hp with hl | hr
    · exact ⟨false, hl⟩
    · exact ⟨true, hr⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro b d hbd
    apply h₂
    exact (hf b).eq_of_nhds.trans ((congrArg (fun i => a i u) hbd).trans
      (hf d).eq_of_nhds.symm)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

end PseudoRiemannian.Penrose.SpacetimeAtlas
