import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobalSpray

/-! # Extending a coordinate geodesic off a compact parameter interval -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable section

namespace FermiJet

local notation "P" => (V × V)

private def joinAt (s : ℝ) (f h : ℝ → P) (u : ℝ) := if u < s then f u else h u

private theorem join_solution {f h : ℝ → P} {s t : ℝ} {D : Set P} {v : P → P}
    (he : f s = h s)
    (hl : t ≤ s → f t ∈ D ∧ HasDerivAt f (v (f t)) t)
    (hr : s ≤ t → h t ∈ D ∧ HasDerivAt h (v (h t)) t) :
    joinAt s f h t ∈ D ∧ HasDerivAt (joinAt s f h) (v (joinAt s f h t)) t := by
  rcases lt_trichotomy t s with hts | heq | hst
  · have eq : joinAt s f h =ᶠ[𝓝 t] f := by
      filter_upwards [gt_mem_nhds hts] with x hx
      exact ite_eq_left hx
    rw [eq.eq_of_nhds]
    exact ⟨(hl hts.le).1,(hl hts.le).2.congr_of_eventuallyEq eq⟩
  · subst s
    have e : joinAt t f h t = h t := ite_eq_right (lt_irrefl _)
    rw [e]
    refine ⟨(hr le_rfl).1, ?_⟩
    have h₁ : HasDerivWithinAt (joinAt t f h) (v (h t)) (Iic t) t := by
      rw [← he]
      refine (hl le_rfl).2.hasDerivWithinAt.congr ?_ (e.trans he.symm)
      intro x hx
      rcases (show x ≤ t from hx).eq_or_lt with rfl | hxt
      · exact e.trans he.symm
      · exact ite_eq_left hxt
    have h₂ : HasDerivWithinAt (joinAt t f h) (v (h t)) (Ici t) t :=
      (hr le_rfl).2.hasDerivWithinAt.congr (fun _ h => ite_eq_right (not_lt.mpr h)) e
    exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · have eq : joinAt s f h =ᶠ[𝓝 t] h := by
      filter_upwards [lt_mem_nhds hst] with x hx
      exact ite_eq_right (not_lt.mpr hx.le)
    rw [eq.eq_of_nhds]
    exact ⟨(hr hst.le).1,(hr hst.le).2.congr_of_eventuallyEq eq⟩

variable {g : MetricField 4}

private theorem spray_solution (hg : g.IsSmooth 2) {z : P} (hz : z.1 ∈ g.domain) (s : ℝ) :
    ∃ f : ℝ → P, f s = z ∧ ∀ᶠ r in 𝓝 s, (f r).1 ∈ g.domain ∧
      HasDerivAt f (chartSpray g (f r)) r := by
  obtain ⟨f,hf,ε,hε,hd⟩ :=
    (chartSpray_smooth (p := z) hg hz).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s
  have hs : s ∈ Ioo (s-ε) (s+ε) := ⟨by linarith,by linarith⟩
  have hm : (f s).1 ∈ g.domain := by rwa [hf]
  refine ⟨f,hf,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs,
    (hd s hs).continuousAt.fst (g.isOpen_domain.mem_nhds hm)] with r hr hm'
  exact ⟨hm',hd r hr⟩

private theorem extend_phase {z : ℝ → P} {T : ℝ} (hT : 0 < T)
    (hg : g.IsSmooth 2) (hm : ∀ t ∈ Icc (0:ℝ) T, (z t).1 ∈ g.domain)
    (hd : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt z (chartSpray g (z t)) t) :
    ∃ a b : ℝ, a < 0 ∧ T < b ∧ ∃ w : ℝ → P, EqOn w z (Icc 0 T) ∧
      ∀ t ∈ Ioo a b, (w t).1 ∈ g.domain ∧ HasDerivAt w (chartSpray g (w t)) t := by
  obtain ⟨f,hf,hf'⟩ := spray_solution hg (hm 0 ⟨le_rfl,hT.le⟩) 0
  obtain ⟨k,hk,hk'⟩ := spray_solution hg (hm T ⟨hT.le,le_rfl⟩) T
  obtain ⟨a,u,hau,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf'
  obtain ⟨v,b,hvb,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hk'
  let w := joinAt 0 f z
  refine ⟨a,b,hau.1,hvb.2,joinAt T w k,?_,?_⟩
  · intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · exact (ite_eq_right (lt_irrefl _)).trans hk
    · exact (ite_eq_left h).trans (ite_eq_right (not_lt.mpr ht.1))
  · intro t ht
    have e : w T = k T := (ite_eq_right (not_lt.mpr hT.le)).trans hk.symm
    let D := {p : P | p.1 ∈ g.domain}
    refine join_solution (D := D) e (fun h => ?_) (fun h => hv ⟨hvb.1.trans_le h,ht.2⟩)
    exact join_solution (D := D) hf (fun h0 => hu ⟨ht.1,h0.trans_lt hau.2⟩)
      (fun h0 => ⟨hm _ ⟨h0,h⟩, hd _ ⟨h0,h⟩⟩)

private theorem phase_C3 {z : ℝ → P} {I : Set ℝ} (ho : IsOpen I)
    (hg : g.IsSmooth 2) (hm : ∀ t ∈ I, (z t).1 ∈ g.domain)
    (hd : ∀ t ∈ I, HasDerivAt z (chartSpray g (z t)) t) :
    ContDiffOn ℝ 3 (fun t => (z t).1) I := by
  have hfield (t) (ht : t ∈ I) := chartSpray_smooth (p := z t) hg (hm t ht)
  have h1 : ContDiffOn ℝ 1 z I := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
    have h : ContinuousOn (chartSpray g ∘ z) I := fun t ht =>
      ((hfield t ht).continuousAt.comp (hd t ht).continuousAt).continuousWithinAt
    exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (h.congr fun t ht => (hd t ht).deriv)⟩
  have h2 : ContDiffOn ℝ 2 z I := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
    have h : ContDiffOn ℝ 1 (chartSpray g ∘ z) I := fun t ht =>
      ((hfield t ht).comp t (h1.contDiffAt (ho.mem_nhds ht))).contDiffWithinAt
    exact ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp,
      h.congr fun t ht => (hd t ht).deriv⟩
  have hv (t) (ht : t ∈ I) : HasDerivAt (fun r => (z r).1) (z t).2 t :=
    (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  rw [show (3 : WithTop ℕ∞) = 2+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
  exact ⟨fun t ht => (hv t ht).differentiableAt.differentiableWithinAt, by simp,
    h2.snd.congr (fun t ht => (hv t ht).deriv)⟩


private theorem velocity_deriv {z : ℝ → P} {r : ℝ} {w : P}
    (hz : HasDerivAt z w r) : HasDerivAt (fun u => (z u).2) w.2 r :=
  (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt r hz

private theorem phase_geo {I : Set ℝ} (hI : IsOpen I)
    (z : ℝ → P) (c : ℝ → V)
    (hz : ∀ r ∈ I, HasDerivAt z (chartSpray g (z r)) r)
    (he : ∀ r ∈ I, c r = (z r).1)
    (hc : ∀ r ∈ I, HasDerivAt c (z r).2 r) (r : ℝ) (hr : r ∈ I) :
    g.IsGeodesicAt c r := by
  have hvel (j : Fin 4) : curveVel c j =ᶠ[𝓝 r] fun t => (z t).2 j := by
    filter_upwards [hI.mem_nhds hr] with t ht
    exact (hasDerivAt_pi.mp (hc t ht) j).deriv
  have hv : HasDerivAt (fun t => (z t).2) (chartSpray g (z r)).2 r :=
    velocity_deriv (hz r hr)
  intro i
  have heq : curveAcc c i r = (chartSpray g (z r)).2 i := by
    have h := ((hasDerivAt_pi.mp hv i).congr_of_eventuallyEq (hvel i)).deriv
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]
    exact h
  rw [heq, he r hr]
  simp_rw [fun j => (hvel j).eq_of_nhds]
  exact neg_add_cancel _

/-- The coordinate geodesic only needs to be C² and solve its equation on
the original segment. The extended curve acquires C³ regularity from the spray. -/
theorem extend_coordinates {c : ℝ → V} {T : ℝ} (hT : 0 < T) (hg : g.IsSmooth 2)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ContDiffAt ℝ 2 c t)
    (hgeo : g.IsGeodesic c (Icc 0 T)) :
    ∃ a b : ℝ, a < 0 ∧ T < b ∧ ∃ d : ℝ → V, EqOn d c (Icc 0 T) ∧
      deriv d 0 = deriv c 0 ∧ ContDiffOn ℝ 3 d (Ioo a b) ∧ g.IsGeodesic d (Ioo a b) := by
  obtain ⟨a,b,ha,hb,z,he,hz⟩ := extend_phase (z := phaseCurve c) hT hg
    (fun t ht => (hgeo t ht).1) (fun t ht => phaseCurve_hasDerivAt (hc t ht) (hgeo t ht).2)
  have hm (t) (ht : t ∈ Ioo a b) := (hz t ht).1
  have hd (t) (ht : t ∈ Ioo a b) := (hz t ht).2
  have hp (t) (ht : t ∈ Ioo a b) : HasDerivAt (fun r => (z r).1) (z t).2 t :=
    (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  refine ⟨a,b,ha,hb,fun r => (z r).1,fun _ ht => congrArg Prod.fst (he ht),?_,
    phase_C3 isOpen_Ioo hg hm hd,fun r hr => ⟨hm _ hr,
      phase_geo isOpen_Ioo z (fun t => (z t).1) hd (fun _ _ => rfl) hp r hr⟩⟩
  have hv : HasDerivAt (fun r => (z r).1) (z 0).2 0 :=
    (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt 0 (hd 0 ⟨ha,hT.trans hb⟩)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  rw [hv.deriv, he h0]
  ext i
  exact (hasDerivAt_pi.mp ((hc 0 h0).differentiableAt (by norm_num)).hasDerivAt i).deriv

end FermiJet
end
end PseudoRiemannian.Penrose
