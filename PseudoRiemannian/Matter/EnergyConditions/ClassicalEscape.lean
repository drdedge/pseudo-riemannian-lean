import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Escaping chronological sequences

Local exits for a relation `J` yield a chain with no limit. A compatible
metric serves only to choose the size of the steps. Open chronology and
push-up then let us approximate the chain by a strictly ordered one.
The argument works in either time orientation.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology TopologicalSpace

private noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private theorem scale_lim : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

section Metric

variable {M : Type*} [MetricSpace M]

/-- Choose the largest scale achievable by any admissible exit. -/
private theorem choose_exit (P : M → Prop) (x : M) (h : ∃ y, P y ∧ y ≠ x) :
    ∃ y, P y ∧ ∀ k, (∃ w, P w ∧ scale k ≤ dist x w) → scale k ≤ dist x y := by
  classical
  obtain ⟨w,hw,hne⟩ := h
  obtain ⟨n,hn⟩ := (scale_lim.eventually (gt_mem_nhds (dist_pos.mpr hne.symm))).exists
  have hex : ∃ k, ∃ y, P y ∧ scale k ≤ dist x y := ⟨n,w,hw,le_of_lt hn⟩
  obtain ⟨y,hy,hd⟩ := Nat.find_spec hex
  refine ⟨y,hy,fun k hk => le_trans ?_ hd⟩
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add (Nat.cast_le.mpr (Nat.find_min' hex hk)) le_rfl)

/-- The step selection prevents convergence. Near any candidate limit a
single neighbourhood supplies a uniform lower bound on the exit distance. -/
private theorem escape_chain (J : M → M → Prop) (B : M → Prop)
    (exit : ∀ z, ∃ V ∈ 𝓝 z, ∀ x ∈ V, B x → ∃ y, y ∉ V ∧ J x y ∧ B y)
    {p : M} (h : B p) :
    ∃ x : ℕ → M, x 0 = p ∧ (∀ n, B (x n)) ∧ (∀ n, J (x n) (x (n+1))) ∧
      ∀ z, ¬ Tendsto x atTop (𝓝 z) := by
  classical
  let D := {x // B x}
  have step (x : D) : ∃ y : D, J x.val y.val ∧
      ∀ k, (∃ w, (J x.val w ∧ B w) ∧ scale k ≤ dist x.val w) →
        scale k ≤ dist x.val y.val := by
    obtain ⟨V,hV,hstep⟩ := exit x.val
    obtain ⟨w,hw,hJ,hB⟩ := hstep x.val (mem_of_mem_nhds hV) x.property
    obtain ⟨y,⟨hy,hyB⟩,hd⟩ := choose_exit (fun w => J x.val w ∧ B w) x.val
      ⟨w,⟨hJ,hB⟩,fun he => hw (he.symm ▸ mem_of_mem_nhds hV)⟩
    exact ⟨⟨y,hyB⟩,hy,hd⟩
  choose f hf using step
  let u : ℕ → D := Nat.rec ⟨p,h⟩ (fun _ x => f x)
  let x (n : ℕ) := (u n).val
  refine ⟨x,rfl,fun n => (u n).property,fun n => (hf (u n)).1,?_⟩
  intro z hz
  obtain ⟨V,hV,hstep⟩ := exit z
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨k,hk⟩ := (scale_lim.eventually (gt_mem_nhds (half_pos hr))).exists
  change scale k < r / 2 at hk
  have hd := hz.dist (hz.comp (tendsto_add_atTop_nat 1))
  rw [dist_self] at hd
  obtain ⟨n,hn,hn',hd'⟩ := ((hz.eventually hV).and
    ((Metric.tendsto_nhds.mp hz _ (half_pos hr)).and
      (hd.eventually (gt_mem_nhds (scale_pos k))))).exists
  obtain ⟨w,hw,hwJ,hwB⟩ := hstep _ hn (u n).property
  apply not_le_of_gt hd'
  apply (hf (u n)).2 k
  refine ⟨w,⟨hwJ,hwB⟩,le_of_not_gt fun hlt => hw (hsub ?_)⟩
  exact (dist_triangle_left w z (x n)).trans_lt
    ((add_lt_add (hlt.trans hk) hn').trans_eq (add_halves r))

/-- Perturb each event into its chronological past while keeping it in
the open chronological future of the preceding perturbation. -/
private theorem chronological_approximation (R J : M → M → Prop)
    (hf : ∀ a, IsOpen {b | R a b}) (hp : ∀ a, a ∈ closure {b | R b a})
    (push : ∀ ⦃a x y⦄, R a x → J x y → R a y)
    (x : ℕ → M) (hx : ∀ n, J (x n) (x (n+1)))
    (he : ∀ z, ¬ Tendsto x atTop (𝓝 z)) :
    ∃ a : ℕ → M, (∀ n, R (a n) (x n)) ∧ (∀ n, R (a n) (a (n+1))) ∧
      ∀ z, ¬ Tendsto a atTop (𝓝 z) := by
  classical
  let D (n : ℕ) := {b // R b (x n) ∧ dist b (x n) < scale n}
  obtain ⟨b,hb,hb'⟩ := mem_closure_iff_nhds.mp (hp (x 0)) _
    (Metric.ball_mem_nhds _ (scale_pos 0))
  have step (n : ℕ) (a : D n) : ∃ c : D (n+1), R a.val c.val := by
    obtain ⟨c,⟨hc,hac⟩,hc'⟩ := mem_closure_iff_nhds.mp (hp (x (n+1))) _
      (inter_mem (Metric.ball_mem_nhds _ (scale_pos (n+1)))
        ((hf a.val).mem_nhds (push a.property.1 (hx n))))
    exact ⟨⟨c,hc',hc⟩,hac⟩
  choose f hstep using step
  let u : ∀ n, D n := Nat.rec ⟨b,hb',hb⟩ f
  let a (n : ℕ) := (u n).val
  refine ⟨a,fun n => (u n).property.1,fun n => hstep n (u n),?_⟩
  intro z hz
  exact he z (hz.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds scale_lim (fun _ => dist_nonneg) (fun n => (u n).property.2.le)))

end Metric

/-- Starting from a point satisfying `B`, repeated exits from compact
neighbourhoods yield an endless chronological sequence. -/
theorem escape_sequence {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M]
    (R J : M → M → Prop) (B : M → Prop)
    (hf : ∀ a, IsOpen {b | R a b}) (hp : ∀ a, a ∈ closure {b | R b a})
    (push : ∀ ⦃a x y⦄, R a x → J x y → R a y)
    (exit : ∀ z, ∃ U ∈ 𝓝 z, ∀ K : Set M, IsCompact K → K ⊆ U →
      ∀ x ∈ interior K, B x → ∃ y, y ∉ interior K ∧ J x y ∧ B y)
    {p : M} (h : B p) :
    ∃ x a : ℕ → M, x 0 = p ∧ (∀ n, B (x n) ∧ R (a n) (x n)) ∧
      (∀ n, R (a n) (a (n+1))) ∧ ∀ z, ¬ Tendsto a atTop (𝓝 z) := by
  let _ := metrizableSpaceMetric M
  have local_exit (z : M) : ∃ V ∈ 𝓝 z, ∀ x ∈ V, B x → ∃ y, y ∉ V ∧ J x y ∧ B y := by
    obtain ⟨U,hU,he⟩ := exit z
    obtain ⟨K,hK,hKU,hc⟩ := local_compact_nhds hU
    exact ⟨interior K,interior_mem_nhds.mpr hK,he K hc hKU⟩
  obtain ⟨x,h0,hB,hJ,he⟩ := escape_chain J B local_exit h
  obtain ⟨a,ha,hR,hae⟩ := chronological_approximation R J hf hp push x hJ he
  exact ⟨x,a,h0,fun n => ⟨hB n,ha n⟩,hR,hae⟩

end PseudoRiemannian.Penrose
