import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetAdapted
import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetExtend
import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJetFrame
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeFrame

/-! # Null Fermi coordinates from one ordinary chart

The starting chart need only contain the compact injective segment. The
geodesic is extended a little at each end using the spray, a parallel
frame is obtained by a linear ODE, and the quadratic map gives a single
coordinate change near the compact axis. Closure of the atlas under smooth
reparametrization then supplies the required atlas index.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable section

namespace FermiJet

variable {g : MetricField 4} {T : ℝ}

theorem exists_of_geodesic {c : ℝ → V} (hg : g.IsSmooth 4) (hT : 0 < T)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ContDiffAt ℝ 2 c t)
    (hgeo : g.IsGeodesic c (Icc 0 T)) (hv : deriv c 0 ≠ 0) :
    ∃ F : FermiJet g, EqOn F.c c (Icc 0 T) ∧ Icc 0 T ⊆ F.I := by
  have hg2 : g.IsSmooth 2 := fun i j => (hg i j).of_le (by norm_num)
  obtain ⟨a,b,ha,hb,d,he,hh,hd,hdg⟩ := extend_coordinates hT hg2 hc hgeo
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨ha,hT.trans hb⟩
  have hv' : velocityField d 0 ≠ 0 := by
    rw [velocity_eq ((hd.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by norm_num)), hh]
    exact hv
  obtain ⟨E₀,hinv,h0E⟩ := complete_velocity hv'
  obtain ⟨p,hap,hp⟩ := exists_between ha
  obtain ⟨q,hq,hqb⟩ := exists_between hb
  have hsub : Icc p q ⊆ Ioo a b := Icc_subset_Ioo hap hqb
  have hm : MapsTo d (Ioo a b) g.domain := fun t ht => (hdg t ht).1
  obtain ⟨E,_,hdet,hcol,hdE⟩ := exists_parallel_matrix (B := transport g d)
    (v := velocityField d) hp.le (hT.trans hq).le
    (fun i j => ((transport_regular isOpen_Ioo hg hd hm i j).continuousOn.mono hsub))
    (fun t ht => transport_velocity isOpen_Ioo hd hdg (hsub ht)) hinv h0E
  have hsub' : Ioo p q ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  obtain ⟨F,hcF,hI⟩ := of_transport (E := E) isOpen_Ioo hg (hd.mono hsub') (fun _ ht => hm (hsub' ht))
    (fun t ht => hdet t (Ioo_subset_Icc_self ht))
    (fun t ht => hcol t (Ioo_subset_Icc_self ht))
    (fun t ht => hdE t (Ioo_subset_Icc_self ht))
  refine ⟨F,?_,?_⟩
  · rw [hcF]
    exact he
  · rw [hI]
    exact Icc_subset_Ioo hp hq

end FermiJet

namespace SplitAtlas

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {γ : ℝ → ℝ × X} {T : ℝ} {i : ι}

/-- A compact injective null segment in a C⁴ metric chart has a null Fermi
chart in an atlas closed under ordinary C³ coordinate changes of that chart. -/
theorem adapted_of_regular_chart (ha : A.Reparametrizes i) (hg : (A.atlas.chart i).IsSmooth 4)
    (hT : 0 < T) (h : A.NullArc γ 0 T) (hi : ∀ t ∈ Icc 0 T, γ t ∈ (A.coord i).source)
    (hinj : InjOn γ (Icc 0 T)) : A.Adapted γ T := by
  have hh (t) (ht : t ∈ Icc 0 T) := (h t ht).2 i (hi t ht)
  have hgeo : (A.atlas.chart i).IsGeodesic (A.coord i ∘ γ) (Icc 0 T) := by
    intro t ht
    refine ⟨?_,(hh t ht).2.1⟩
    rw [← A.target]
    exact (A.coord i).map_source (hi t ht)
  obtain ⟨F,hc,hs⟩ := FermiJet.exists_of_geodesic hg hT (fun t ht => (hh t ht).1)
    hgeo (hh 0 ⟨le_rfl,hT.le⟩).2.2.2.ne_zero
  have hj : InjOn F.c (Icc 0 T) := by
    intro s hs' t ht he
    rw [hc hs',hc ht] at he
    exact hinj hs' ht ((A.coord i).injOn (hi _ hs') (hi _ ht) he)
  obtain ⟨P⟩ := F.exists_tube hs hj
  exact adapted_of_tube ha hT h hi P (fun _ ht => (hc ht).symm)

end SplitAtlas
end
end PseudoRiemannian.Penrose
