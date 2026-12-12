import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Radial energy along a locally Lipschitz curve -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)

/-- With the initial endpoint fixed, the terminal velocity is C¹ in the other
endpoint. Its squared metric length is therefore locally Lipschitz along the
curve, including at the ends of the parameter interval. -/
theorem NormalVariation.energy_locallyLipschitz {g : MetricField 4} {D : Set V}
    (F : NormalVariation g D) (hg : g.IsSmooth 2) {x : V} (hx : x ∈ D)
    {a b : ℝ} {c : ℝ → V} (hm : MapsTo c (Icc a b) D)
    (hc : LocallyLipschitzOn (Icc a b) c) :
    LocallyLipschitzOn (Icc a b) (fun s =>
      g.inner (c s) ((F.toNormalPatch hg).R x (c s)) ((F.toNormalPatch hg).R x (c s))) := by
  let R := (F.toNormalPatch hg).R x
  let e := fun y => g.inner y (R y) (R y)
  intro t ht
  have hv : ContDiffAt ℝ 1 R (c t) :=
    (F.velocity_regular hx (hm ht) (right_mem_Icc.mpr zero_le_one)).comp (c t)
      (f := fun y => ((x,y),(1:ℝ))) (by fun_prop)
  have hg' (i j : Fin 4) : ContDiffAt ℝ 1 (fun y => g.val y i j) (c t) :=
    ((hg i j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (g.isOpen_domain.mem_nhds ((F.toNormalPatch hg).domain (hm ht)))
  have he : ContDiffAt ℝ 1 e (c t) := by
    unfold e MetricField.inner
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    exact ((hg' i j).mul (contDiffAt_pi.mp hv i)).mul (contDiffAt_pi.mp hv j)
  obtain ⟨K, U, hU, hK⟩ := he.exists_lipschitzOnWith
  obtain ⟨L, W, hW, hL⟩ := hc ht
  refine ⟨K * L, W ∩ c ⁻¹' U, inter_mem hW (hc.continuousOn t ht hU), ?_⟩
  exact hK.comp (hL.mono inter_subset_left) (fun _ hs => hs.2)

end PseudoRiemannian.Penrose.SpacetimeAtlas
