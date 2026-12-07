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
  let f : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i y => e.chernTransgression y i
  have hf_smooth : ∀ i : Fin 4, ContDiffOn ℝ 1 (f i) g.domain :=
    fun i => e.contDiffOn_chernTransgression he i
  have hf_cont : ∀ i : Fin 4, ContinuousOn (f i) (Set.Icc a b) :=
    fun i => (hf_smooth i).continuousOn.mono hbox
  have hf_diff : ∀ x ∈ Set.Icc a b, ∀ i : Fin 4,
      HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun x hx i =>
    (differentiableAt_of_contDiffOn g.isOpen_domain (hbox hx) le_rfl (hf_smooth i)).hasFDerivAt
  have hdiv_cont : ContinuousOn (fun x => ∑ i : Fin 4, fderiv ℝ (f i) x (Pi.single i 1))
      (Set.Icc a b) := by
    have hdiv_c0 : ContDiffOn ℝ 0 (fun x => ∑ i : Fin 4, partialDeriv i (f i) x) g.domain :=
      ContDiffOn.sum fun i _ => contDiffOn_partialDeriv i g.isOpen_domain (hf_smooth i)
    exact hdiv_c0.continuousOn.mono hbox
  have hdiv_int : MeasureTheory.IntegrableOn
      (fun x => ∑ i : Fin 4, fderiv ℝ (f i) x (Pi.single i 1)) (Set.Icc a b) :=
    hdiv_cont.integrableOn_Icc
  have hcongr :
      (∫ x in Set.Icc a b, (e.coframe x).det * g.gaussBonnetDensity x) =
      (∫ x in Set.Icc a b, ∑ i : Fin 4, fderiv ℝ (f i) x (Pi.single i 1)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simpa [f, partialDeriv] using
      (e.sum_partialDeriv_chernTransgression_eq_det_mul_gaussBonnet (hbox hx) he).symm
  rw [hcongr]
  refine MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle f
    (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty hf_cont ?_ hdiv_int
  intro x hx i
  have hx_Icc : x ∈ Set.Icc a b := by
    have hmem : ∀ j : Fin 4, x j ∈ Set.Ioo (a j) (b j) := fun j => hx.1 j (Set.mem_univ j)
    exact ⟨fun j => (hmem j).1.le, fun j => (hmem j).2.le⟩
  exact hf_diff x hx_Icc i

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
