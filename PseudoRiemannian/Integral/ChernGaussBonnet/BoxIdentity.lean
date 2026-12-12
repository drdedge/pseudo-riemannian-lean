import PseudoRiemannian.Integral.ChernGaussBonnet.TransgressionDiv

/-!
# Integrated 4D Chern–Gauss–Bonnet identity on a coordinate box

Part of the 4D Chern–Gauss–Bonnet formalization (`PseudoRiemannian.Integral.ChernGaussBonnet`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace OrthonormalCoframe

/-! ### 5. Integrated 4D Chern–Gauss–Bonnet identity on a coordinate box -/

/-- **Integrated 4D Chern–Gauss–Bonnet identity on a coordinate box**:
for a `C^3` orthonormal coframe `e` on `g.domain` and any coordinate box `Set.Icc a b ⊆ g.domain`
(`a ≤ b`), the integral of `(e.coframe x).det * g.gaussBonnetDensity x` over `Set.Icc a b` equals
the signed sum of boundary face integrals of `e.chernTransgression`. -/
theorem integral_chernGaussBonnet_box {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (he : e.IsSmooth 3) :
    (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) =
      ∑ i : Fin 4,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (a i) y) i)) := by
  have hcongr :
      (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) =
      (∫ x in Set.Icc a b, ∑ i : Fin 4, partialDeriv i (fun y => e.chernTransgression y i) x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    exact (e.sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet (hbox hx) he).symm
  rw [hcongr]
  exact integral_sum_partialDeriv_box g.isOpen_domain hle hbox
    (f := fun i y => e.chernTransgression y i) fun i => e.contDiffOn_chernTransgression he i

/-- **Integrated 4D Chern–Gauss–Bonnet identity with metric volume density `√|det g|`**:
when `0 < (e.coframe x).det` on `Set.Icc a b ⊆ g.domain`, the integral of
`g.volDensity x * g.gaussBonnetDensity x` over `Set.Icc a b` equals the boundary flux
of `e.chernTransgression`. -/
theorem integral_volDensity_gaussBonnet_box {g : MetricField 4} {s : ℝ}
    (e : OrthonormalCoframe 3 g s) {a b : Fin 4 → ℝ} (hle : a ≤ b)
    (hbox : Set.Icc a b ⊆ g.domain) (he : e.IsSmooth 3)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < (e.coframe x).det) :
    (∫ x in Set.Icc a b, g.volDensity x * g.gaussBonnetDensity x) =
      ∑ i : Fin 4,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            e.chernTransgression (i.insertNth (a i) y) i)) := by
  have hcongr :
      (∫ x in Set.Icc a b, g.volDensity x * g.gaussBonnetDensity x) =
      (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [e.det_eq_volDensity (hbox hx) (hpos x hx)]
  rw [hcongr]
  exact e.integral_chernGaussBonnet_box hle hbox he

end OrthonormalCoframe

end PseudoRiemannian
