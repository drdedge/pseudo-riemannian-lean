import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurveMilneGeo

/-! # The shortest-lift causal criterion implies actual causal reachability -/

namespace PseudoRiemannian.Penrose.Milne

open Set Filter Real
open scoped Topology ContDiff
noncomputable section

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "S" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))


private theorem wedge_segment {x y : V} (hx : x ∈ wedge) (hy : y ∈ wedge)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ wedge := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a + t * (b - a) := by
    rcases le_total a b with ha'|hb'
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht.1 (sub_nonneg.mpr ha'))
    nlinarith only [hb, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb')]
  have hp := h _ _ hx.1 hy.1
  have hm := h _ _ hx.2 hy.2
  constructor
  · unfold plus at hp ⊢
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linarith
  · unfold minus at hm ⊢
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linarith

private theorem cone_velocity {v : V} (h : Cone (v 0) (v 1) (v 2) (v 3))
    (hv : v ≠ 0) : 0 < v 0 ∧ ηprod v v ≤ 0 := by
  have hsq := h.2
  constructor
  · refine h.1.lt_of_ne ?_
    intro he
    rw [← he] at hsq
    apply hv
    ext i
    fin_cases i
    · exact he.symm
    · change v 1 = 0
      nlinarith [sq_nonneg (v 2),sq_nonneg (v 3)]
    · change v 2 = 0
      nlinarith [sq_nonneg (v 1),sq_nonneg (v 3)]
    · change v 3 = 0
      nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
  · unfold ηprod
    nlinarith

variable (A : SplitAtlas Space S)
  (hcoord : ∀ i p, A.coord i p = develop p.1 p.2.1 (torusPatch i p.2.2))
  (hsource : ∀ i p, p ∈ (A.coord i).source ↔ p.2.2 ∈ (torusPatch i).source)
  (hmetric : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v w,
    (A.atlas.chart i).inner x v w = ηprod v w)
  (hclock : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ v : V,
    (∑ k : Fin 4, (A.coframe i).coframe x 0 k * v k) = v 0)
  (hgamma : ∀ i x, x ∈ (A.atlas.chart i).domain → ∀ j k l,
    (A.atlas.chart i).christoffel j k l x = 0)

include hcoord hsource hmetric hclock hgamma in
/-- The covering chord stays in the open wedge by convexity. Locally its
projection is an affine line transformed by a single boost. The lift can
change from chart to chart without introducing any joints. -/
theorem reaches_of_causal {p q : Event} (h : Causal p q) : A.Reaches p q := by
  by_cases he : p = q
  · subst q; exact .refl
  obtain ⟨y,z,hy,hz,hl⟩ := (causal_iff_lifted p q).mp h
  let o := torusPatch p.2.2 p.2.2
  have ho : wrap o = p.2.2 := wrap_patch (torusPatch_centre _)
  let x := develop p.1 p.2.1 0
  let w := develop q.1 q.2.1 ![y,z]
  have hx : projectLift o x = p := by
    unfold x
    rw [project_develop, zero_add, ho]
  have hw : projectLift o w = q := by
    unfold w
    rw [project_develop]
    have hw' : wrap ![y,z] = q.2.2 - p.2.2 := Prod.ext hy hz
    have ha (u v : B) : wrap (u+v) = wrap u + wrap v := by
      ext <;> simp [wrap]
    rw [ha, hw', ho, sub_add_cancel]
  have hv : w - x ≠ 0 := by
    intro hz'
    exact he (hx.symm.trans ((congrArg (projectLift o) (sub_eq_zero.mp hz').symm).trans hw))
  have hcone : Cone ((w-x) 0) ((w-x) 1) ((w-x) 2) ((w-x) 3) := by
    simpa [x,w,develop,Lifted,tau,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hl
  obtain ⟨hp,hn⟩ := cone_velocity hcone hv
  have hleg := projected_leg A hcoord hsource hmetric hclock hgamma o x (w-x) hp hn
    (wedge_segment (develop_mem _ _ _) (develop_mem _ _ _))
  rw [show x + (w - x) = w by abel, hx, hw] at hleg
  exact Relation.ReflTransGen.single hleg

end
end PseudoRiemannian.Penrose.Milne
