import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A local family of paths near equilibrium

The parameter multiplying the integral is allowed to vary through zero.
At a constant equilibrium path, the derivative of the resulting residual
map is the identity, so the Banach inverse function theorem applies.
-/

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Filter Topology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Solve the scaled integral equation jointly in the time scale and the
initial datum. Here `C` inserts constant paths, `L` integrates and `F` acts
on paths. The inverse also preserves every nearby equilibrium. -/
theorem exists_local_path_family (C : E →L[ℝ] P) (L : P →L[ℝ] P) (F : P → P) (p : E)
    (hF : ContDiffAt ℝ 2 F (C p)) (h0 : F (C p) = 0) :
    ∃ Ψ : ℝ × E → P, ContDiffAt ℝ 2 Ψ (0, p) ∧ Ψ (0, p) = C p ∧
      (∀ᶠ z in 𝓝 ((0 : ℝ), p), Ψ z = C z.2 + z.1 • L (F (Ψ z))) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), p), F (C z.2) = 0 → Ψ z = C z.2 := by
  let a : ℝ × P := (0, C p)
  let B : ℝ × P → P := fun w => L (F w.2)
  let G : ℝ × P → ℝ × P := fun w => (w.1, w.2 - w.1 • B w)
  have ha : G a = a := by simp [G, a]
  have hB : ContDiffAt ℝ 2 B a :=
    L.contDiff.contDiffAt.comp a (hF.comp a contDiffAt_snd)
  have hG : ContDiffAt ℝ 2 G a :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul hB))
  -- Both factors of the nonlinear term vanish at the base point.
  have hd : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ (ℝ × P) : ℝ × P →L[ℝ] ℝ × P) a := by
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := a)
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := a)
    have dB := (hB.differentiableAt (by decide)).hasFDerivAt
    convert! h₁.prodMk (h₂.sub (h₁.smul dB)) using 1
    ext w <;> simp [a, B, h0]
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let H := hG.localInverse hd hn
  have hH : ContDiffAt ℝ 2 H a := ha ▸ hG.to_localInverse hd hn
  have hleft : ∀ᶠ w in 𝓝 a, H (G w) = w :=
    (hG.hasStrictFDerivAt hd hn).eventually_left_inverse
  have hright : ∀ᶠ w in 𝓝 a, G (H w) = w := by
    have h : ∀ᶠ w in 𝓝 (G a), G (H w) = w :=
      (hG.hasStrictFDerivAt hd hn).eventually_right_inverse
    rwa [ha] at h
  let I : ℝ × E → ℝ × P := fun z => (z.1, C z.2)
  have hI : ContDiffAt ℝ 2 I (0, p) :=
    contDiffAt_fst.prodMk (C.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have ht : Tendsto I (𝓝 (0, p)) (𝓝 a) := hI.continuousAt
  refine ⟨fun z => (H (I z)).2, (hH.comp (f := I) (0, p) hI).snd, ?_, ?_, ?_⟩
  · have h := hleft.self_of_nhds
    rw [ha] at h
    exact congrArg Prod.snd h
  · filter_upwards [ht.eventually hright] with z hz
    have h₁ : (H (I z)).1 = z.1 := congrArg Prod.fst hz
    have h₂ : (H (I z)).2 - (H (I z)).1 • B (H (I z)) = C z.2 := congrArg Prod.snd hz
    rw [h₁] at h₂
    exact sub_eq_iff_eq_add.mp h₂
  · filter_upwards [ht.eventually hleft] with z hz hzero
    have h : G (I z) = I z := by simp [G, I, B, hzero]
    rw [h] at hz
    exact congrArg Prod.snd hz

end PseudoRiemannian.Penrose.SpacetimeAtlas
