import PseudoRiemannian.Matter.EnergyConditions.PenroseFermiJet

/-! # Parallel transport coefficients and regularity along a geodesic -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable section

namespace FermiJet

/-- Complete a prescribed nonzero velocity to an invertible frame by replacing
one coordinate basis vector and swapping its column into first place. -/
theorem complete_velocity {v : V} (hv : v ≠ 0) :
    ∃ E : M, E.det ≠ 0 ∧ ∀ i, E i 0 = v i := by
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let σ := Equiv.swap 0 k
  let E : M := Matrix.of fun i j =>
    (if j = 0 then v i else 0) + if j = σ i then (if i = k then 0 else 1) else 0
  have he (x : V) (i : Fin 4) : (E *ᵥ x) i = v i * x 0 +
      (if i = k then 0 else 1) * x (σ i) := by
    simp [E, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul]
  refine ⟨E,?_,?_⟩
  · intro h
    obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have h0 : x 0 = 0 := by
      have e := congrFun hz k
      rw [he] at e
      simpa [hk] using e
    apply hx
    ext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    by_cases hi : i = k
    · simpa [hi,σ] using h0
    have e := congrFun hz i
    rw [he] at e
    simpa [h0,hi] using e
  · intro i
    have hσ : 0 = σ i ↔ k = i := by rw [← σ.injective.eq_iff]; simp [σ]
    by_cases hi : i = k <;> simp [E, hσ, hi, Ne.symm]

variable {g : MetricField 4} {I : Set ℝ} {c : ℝ → V}

def velocityField (c : ℝ → V) (t : ℝ) : V := fun a => curveVel c a t

def transport (g : MetricField 4) (c : ℝ → V) (t : ℝ) : M :=
  Matrix.of fun a d => -(∑ b, curveVel c b t * g.christoffel a b d (c t))

theorem velocity_eq (hc : DifferentiableAt ℝ c 0) :
    velocityField c 0 = deriv c 0 :=
  funext fun a => (hasDerivAt_pi.mp hc.hasDerivAt a).deriv

theorem transport_velocity (ho : IsOpen I) (hc : ContDiffOn ℝ 3 c I)
    (hgeo : g.IsGeodesic c I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (velocityField c) (transport g c t *ᵥ velocityField c t) t := by
  apply hasDerivAt_pi.mpr
  intro a
  have hd : ContDiffOn ℝ 2 (curveVel c a) I :=
    (contDiffOn_pi.mp hc a).deriv_of_isOpen ho (by norm_num)
  have hh := (hd.contDiffAt (ho.mem_nhds ht)).differentiableAt (by norm_num)
  have he : (transport g c t *ᵥ velocityField c t) a = deriv (curveVel c a) t := by
    have h := (hgeo t ht).2 a
    rw [show deriv (curveVel c a) t = curveAcc c a t by
      simp [curveAcc, iteratedDeriv_succ]; rfl, eq_neg_of_add_eq_zero_left h]
    simp only [transport,velocityField,Matrix.mulVec,dotProduct,Matrix.of_apply,neg_mul,
      Finset.sum_mul,Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [he]
  exact hh.hasDerivAt

theorem transport_regular (ho : IsOpen I) (hg : g.IsSmooth 4)
    (hc : ContDiffOn ℝ 3 c I) (hm : MapsTo c I g.domain) (a d : Fin 4) :
    ContDiffOn ℝ 2 (fun t => transport g c t a d) I := by
  change ContDiffOn ℝ 2 (fun t => -(∑ b, curveVel c b t * g.christoffel a b d (c t))) I
  refine ContDiffOn.neg (ContDiffOn.sum fun b _ => ContDiffOn.mul ?_ ?_)
  · exact (contDiffOn_pi.mp hc b).deriv_of_isOpen ho (by norm_num)
  · have h3 : g.IsSmooth (2+1) := fun i j => (hg i j).of_le (by norm_num)
    exact (g.contDiffOn_christoffel h3 a b d).comp (hc.of_le (by norm_num)) hm

private theorem transport_succ {B E : ℝ → M} {k : WithTop ℕ∞} (hk : k ≤ 2)
    (ho : IsOpen I) (hb : ∀ a j, ContDiffOn ℝ 2 (fun t => B t a j) I)
    (hd : ∀ t ∈ I, ∀ a j, HasDerivAt (fun u => E u a j) ((B t * E t) a j) t)
    (he : ∀ a j, ContDiffOn ℝ k (fun t => E t a j) I) (a j : Fin 4) :
    ContDiffOn ℝ (k+1) (fun t => E t a j) I := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen ho]
  refine ⟨fun t ht => (hd t ht a j).differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro h
    subst k
    norm_num at hk
  · have hm : ContDiffOn ℝ k (fun t => ∑ d, B t a d * E t d j) I :=
      ContDiffOn.sum fun d _ => ((hb a d).of_le hk).mul (he d j)
    exact hm.congr (fun t ht => (hd t ht a j).deriv)

theorem transport_C3 {B E : ℝ → M} (ho : IsOpen I)
    (hb : ∀ a j, ContDiffOn ℝ 2 (fun t => B t a j) I)
    (hd : ∀ t ∈ I, ∀ a j, HasDerivAt (fun u => E u a j) ((B t * E t) a j) t) :
    ∀ a j, ContDiffOn ℝ 3 (fun t => E t a j) I := by
  have he : ∀ a j, ContDiffOn ℝ 0 (fun t => E t a j) I := by
    intro a j
    rw [contDiffOn_zero]
    exact fun t ht => (hd t ht a j).continuousAt.continuousWithinAt
  have h1 : ∀ a j, ContDiffOn ℝ 1 (fun t => E t a j) I := by
    simpa using transport_succ (k := 0) (by norm_num) ho hb hd he
  have h2 : ∀ a j, ContDiffOn ℝ 2 (fun t => E t a j) I :=
    transport_succ (k := 1) (by norm_num) ho hb hd h1
  exact transport_succ (k := 2) le_rfl ho hb hd h2

/-- Build the quadratic coefficients and their regularity directly from a
solution of the first-order linear parallel transport equation. -/
theorem of_transport {E : ℝ → M} (ho : IsOpen I) (hg : g.IsSmooth 4)
    (hc : ContDiffOn ℝ 3 c I) (hm : MapsTo c I g.domain)
    (hinv : ∀ t ∈ I, (E t).det ≠ 0)
    (hv : ∀ t ∈ I, ∀ a, E t a 0 = velocityField c t a)
    (hd : ∀ t ∈ I, ∀ a j, HasDerivAt (fun u => E u a j)
      ((transport g c t * E t) a j) t) :
    ∃ F : FermiJet g, F.c = c ∧ F.I = I := by
  have he := transport_C3 ho (transport_regular ho hg hc hm) hd
  let H := fun t a i j => -(∑ b, ∑ d, E t b i * E t d j * g.christoffel a b d (c t))
  have hh (a i j : Fin 4) : ContDiffOn ℝ 3 (fun t => H t a i j) I := by
    unfold H
    refine ContDiffOn.neg (ContDiffOn.sum fun b _ => ContDiffOn.sum fun d _ =>
      ((he b i).mul (he d j)).mul ?_)
    exact (g.contDiffOn_christoffel (k := 3) hg a b d).comp hc hm
  have hvel (t) (ht : t ∈ I) (a) : HasDerivAt (fun u => c u a) (E t a 0) t := by
    rw [hv t ht a]
    exact (((contDiffOn_pi.mp hc a).contDiffAt (ho.mem_nhds ht)).differentiableAt
      (by norm_num)).hasDerivAt
  have hp (t) (ht : t ∈ I) (a j) : HasDerivAt (fun u => E u a j) (H t a 0 j) t := by
    have h : H t a 0 j = (transport g c t * E t) a j := by
      simp only [H, hv t ht, velocityField, transport, Matrix.mul_apply, Matrix.of_apply,
        neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      apply congrArg Neg.neg
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h]
    exact hd t ht a j
  exact ⟨⟨I,ho,c,hm,E,H,contDiffOn_pi.mp hc,he,hh,hinv,hvel,hp,fun _ _ _ _ _ => rfl⟩,rfl,rfl⟩

end FermiJet
end
end PseudoRiemannian.Penrose
