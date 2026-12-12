import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCausalWeight

/-! # Regularity of the rescaled velocity of an achronal causal arc -/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped ContDiff Matrix
noncomputable section

local notation "V" => (Fin 4 → ℝ)

private theorem arc_raise_index {g : MetricField 4} {x : V} (hx : x ∈ g.domain)
    (u : V) (μ : Fin 4) :
    ∑ ν, g.inv x μ ν * g.inner x (Pi.single ν 1) u = u μ := by
  have he (ν : Fin 4) : g.inner x (Pi.single ν 1) u = ∑ j, g.val x ν j * u j := by
    unfold MetricField.inner
    rw [Finset.sum_eq_single ν]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, g.sum_inv_mul hx]
  simp

/-- Raising the momentum index gives a C¹ extension of the rescaled velocity.
The argument uses no derivative of the positive weight or of the raw velocity. -/
theorem arc_velocity_extension {g : MetricField 4} (hg : g.IsSmooth 2)
    {c : ℝ → V} {a b : ℝ} (hdom : MapsTo c (Icc a b) g.domain)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t)
    {ρ : ℝ → ℝ}
    (hm : ∀ X : V, ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧
      EqOn (fun t => ρ t * fderiv ℝ (chartEnergy g) (arcJet c t) (0,X)) G (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt G (ρ t * fderiv ℝ (chartEnergy g) (arcJet c t) (X,0)) t) :
    ∃ u : ℝ → V, (∀ t ∈ Icc a b, ContDiffAt ℝ 1 u t) ∧
      EqOn u (fun t => ρ t • deriv c t) (Icc a b) ∧
      ∀ X : V, ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s => 2 * g.inner (c s) X (u s))
          (ρ t * fderiv ℝ (chartEnergy g) (arcJet c t) (X,0)) (Icc a b) t := by
  choose G hG he hd using hm
  let u (t : ℝ) (μ : Fin 4) := ∑ ν, g.inv (c t) μ ν * (G (Pi.single ν 1) t / 2)
  have hval (X : V) (t : ℝ) (ht : t ∈ Icc a b) :
      G X t = 2 * g.inner (c t) X (ρ t • deriv c t) := by
    rw [← he X ht]
    change ρ t * fderiv ℝ (chartEnergy g) (c t,deriv c t) (0,X) = _
    rw [chartEnergy_vertical hg (hdom ht)]
    change ρ t * (2 * g.inner (c t) X (deriv c t)) =
      2 * g.inner (c t) X (fun j => ρ t * deriv c t j)
    rw [g.inner_smul_right]
    ring
  have hu : EqOn u (fun t => ρ t • deriv c t) (Icc a b) := by
    intro t ht
    ext μ
    change (∑ ν, g.inv (c t) μ ν * (G (Pi.single ν 1) t / 2)) = (ρ t • deriv c t) μ
    rw [← arc_raise_index (hdom ht) (ρ t • deriv c t) μ]
    exact Finset.sum_congr rfl fun ν _ => by rw [hval _ t ht]; ring
  refine ⟨u,?_,hu,?_⟩
  · intro t ht
    apply contDiffAt_pi.mpr
    intro μ
    refine ContDiffAt.sum fun ν _ => ?_
    have hi := ((g.contDiffOn_inv hg μ ν).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (g.isOpen_domain.mem_nhds (hdom ht))
    exact (hi.comp t (hc t ht)).mul ((hG (Pi.single ν 1)).contDiffAt.div_const 2)
  · intro X t ht
    have heq : EqOn (fun s => 2 * g.inner (c s) X (u s)) (G X) (Icc a b) := by
      intro s hs
      change 2 * g.inner (c s) X (u s) = G X s
      rw [hu hs]
      exact (hval X s hs).symm
    exact (hd X t ht).hasDerivWithinAt.congr (fun _ h => heq h) (heq ht)

/-- The derivative in a pure position direction contracts the corresponding
metric partial derivatives against two copies of the velocity. -/
theorem chartEnergy_horizontal {g : MetricField 4} (hg : g.IsSmooth 2)
    {x v : V} (hx : x ∈ g.domain) (i : Fin 4) :
    fderiv ℝ (chartEnergy g) (x,v) (Pi.single i 1,0) =
      ∑ j, ∑ k, partialDeriv i (fun y => g.val y j k) x * v j * v k := by
  let X : V := Pi.single i 1
  let d (s : ℝ) := x + s • X
  have h0 : d 0 = x := by simp [d]
  have hd : HasDerivAt d X 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add x)
  have hf : HasFDerivAt (chartEnergy g) (fderiv ℝ (chartEnergy g) (x,v))
      (d 0,v) := by
    rw [h0]
    exact ((chartEnergy_smooth hg (z := (x,v)) hx).differentiableAt (by norm_num)).hasFDerivAt
  have he : HasDerivAt (fun s => (d s,v)) (X,0) 0 :=
    hd.prodMk (hasDerivAt_const (0:ℝ) v)
  apply (hf.comp_hasDerivAt 0 he).unique
  have hval (j k : Fin 4) : HasDerivAt (fun s => g.val (d s) j k)
      (partialDeriv i (fun y => g.val y j k) x) 0 := by
    have h : HasFDerivAt (fun y => g.val y j k) (fderiv ℝ (fun y => g.val y j k) x)
        (d 0) := by
      rw [h0]
      exact (((hg j k).contDiffAt (g.isOpen_domain.mem_nhds hx)).differentiableAt
        (by norm_num)).hasFDerivAt
    exact h.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s => ∑ j, ∑ k, g.val (d s) j k * v j * v k) _ 0
  exact HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => ((hval j k).mul_const (v j)).mul_const (v k)

private theorem arc_inner_basis (g : MetricField 4) (x u : V) (i : Fin 4) :
    g.inner x (Pi.single i 1) u = (g.val x *ᵥ u) i := by
  unfold MetricField.inner
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mulVec,dotProduct]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The raised momentum satisfies the coordinate Euler–Lagrange equation
pointwise. Uniqueness of the one-sided derivative determines both endpoints. -/
theorem arc_momentum_velocity {g : MetricField 4} (hg : g.IsSmooth 2)
    {c : ℝ → V} {a b : ℝ} (hab : a < b) (hdom : MapsTo c (Icc a b) g.domain)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t)
    {ρ : ℝ → ℝ}
    (hm : ∀ X : V, ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧
      EqOn (fun t => ρ t * fderiv ℝ (chartEnergy g) (arcJet c t) (0,X)) G (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt G (ρ t * fderiv ℝ (chartEnergy g) (arcJet c t) (X,0)) t) :
    ∃ w : ℝ → V, (∀ t ∈ Icc a b, ContDiffAt ℝ 1 w t) ∧
      (∀ t ∈ Icc a b, w t = ρ t • deriv c t) ∧
      ∀ t ∈ Icc a b, ∀ i, HasDerivAt (fun s => (g.val (c s) *ᵥ w s) i)
        ((ρ t / 2) * ∑ j, ∑ k, partialDeriv i (fun x => g.val x j k) (c t) *
          deriv c t j * deriv c t k) t := by
  obtain ⟨w,hw,he,hd⟩ := arc_velocity_extension hg hdom hc hm
  refine ⟨w,hw,fun _ h => he h,?_⟩
  intro t ht i
  have hdiff : DifferentiableAt ℝ (fun s => (g.val (c s) *ᵥ w s) i) t := by
    change DifferentiableAt ℝ (fun s => ∑ j, g.val (c s) i j * w s j) t
    refine DifferentiableAt.fun_sum fun j _ => ?_
    have hij := ((hg i j).contDiffAt (g.isOpen_domain.mem_nhds (hdom ht))).differentiableAt
      (by norm_num)
    exact (hij.comp t ((hc t ht).differentiableAt (by norm_num))).fun_mul
      ((contDiffAt_pi.mp (hw t ht) j).differentiableAt (by norm_num))
  have hder := (hd (Pi.single i 1) t ht).div_const 2
  simp only [arc_inner_basis,arcJet,chartEnergy_horizontal hg (hdom ht),
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hder
  rw [mul_comm (ρ t),mul_div_assoc,mul_comm _ (ρ t / 2)] at hder
  exact ((uniqueDiffOn_Icc hab t ht).eq_deriv _
    hdiff.hasDerivAt.hasDerivWithinAt hder) ▸ hdiff.hasDerivAt

end
end PseudoRiemannian.Penrose.SpacetimeAtlas
