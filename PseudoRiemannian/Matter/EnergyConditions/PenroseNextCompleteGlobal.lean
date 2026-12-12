import PseudoRiemannian.Matter.EnergyConditions.PenroseNextComplete
import Mathlib.Analysis.Calculus.MeanValue

/-! # Global existence from a proper function with bounded rate -/

open Set Filter
open scoped Topology

namespace PseudoRiemannian.Penrose.LocalSolution

variable {M : Type*} [TopologicalSpace M] (S : LocalSolution M)

/-- The two-sided derivative bound confines an interval solution to an exhaustion sublevel. -/
theorem exhaustion_bound {ρ : M → ℝ}
    (hρ : ∀ {f t}, S.atTime f t → ∃ d, HasDerivAt (ρ ∘ f) d t ∧ |d| ≤ 1)
    {f : ℝ → M} {a b u v : ℝ} (hf : ∀ t ∈ Ioo a b, S.atTime f t)
    (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    ρ (f v) ≤ ρ (f u) + |v - u| := by
  choose d hd using fun t : Ioo a b => hρ (hf t t.property)
  classical
  let d' (t : ℝ) := if h : t ∈ Ioo a b then d ⟨t, h⟩ else 0
  have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ρ ∘ f) (f' := d') (C := 1)
    (fun t ht => by rw [show d' t = d ⟨t, ht⟩ by exact dif_pos ht]; exact (hd ⟨t, ht⟩).1.hasDerivWithinAt)
    (fun t ht => by rw [show d' t = d ⟨t, ht⟩ by exact dif_pos ht, Real.norm_eq_abs]; exact (hd ⟨t, ht⟩).2) hu hv
  simp only [Function.comp_apply, Real.norm_eq_abs, one_mul] at h
  linarith [le_abs_self (ρ (f v) - ρ (f u))]

/-- Local existence, uniqueness and a proper exhaustion with bounded rate imply
global existence in both directions of time. -/
theorem exists_global_of_exhaustion (ρ : M → ℝ) (hK : ∀ B, IsCompact {x | ρ x ≤ B})
    (hρ : ∀ {f t}, S.atTime f t → ∃ d, HasDerivAt (ρ ∘ f) d t ∧ |d| ≤ 1)
    (x : M) : ∃ f, f 0 = x ∧ ∀ t, S.atTime f t := by
  classical
  let D : Set ℝ := {b | 0 < b ∧ ∃ f, f 0 = x ∧ ∀ t ∈ Ioo (-b) b, S.atTime f t}
  obtain ⟨ε₀, hε₀, U, hU, hlocal⟩ := S.local_exists x
  obtain ⟨f₀, he₀, hf₀⟩ := hlocal x (mem_of_mem_nhds hU) 0
  have hεD : ε₀ ∈ D := ⟨hε₀, f₀, he₀, by simpa using hf₀⟩
  have hD : D.Nonempty := ⟨ε₀, hεD⟩
  have hub : ¬ BddAbove D := by
    intro hb
    let B := sSup D
    have hB : 0 < B := hε₀.trans_le (le_csSup hb hεD)
    obtain ⟨ε, hε, hext⟩ := S.exists_uniform_radius (hK (ρ x + B))
    obtain ⟨b, ⟨hbpos, f, he, hf⟩, hnear⟩ :=
      exists_lt_of_lt_csSup hD (show max (B - ε / 4) 0 < B from max_lt (by linarith) hB)
    have hbB : b ≤ B := le_csSup hb ⟨hbpos, f, he, hf⟩
    have hnear' : B - ε / 4 < b := (le_max_left _ _).trans_lt hnear
    have h₀ : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith, hbpos⟩
    have hmem : MapsTo f (Ioo (-b) b) {y | ρ y ≤ ρ x + B} := by
      intro t ht
      have h := S.exhaustion_bound hρ hf h₀ ht
      rw [he, sub_zero] at h
      have htb : |t| ≤ b := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      exact h.trans (add_le_add_right (htb.trans hbB) _)
    let t := max (b / 2) (b - ε / 4)
    have htpos : 0 < t := (show (0 : ℝ) < b / 2 by linarith).trans_le (le_max_left _ _)
    have htb : t < b := max_lt (by linarith) (by linarith)
    have ht : t ∈ Ioo (-b) b := ⟨by linarith, htb⟩
    have hnt : -t ∈ Ioo (-b) b := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, hright⟩ := hext _ (hmem ht) t
    obtain ⟨l, hl, hleft⟩ := hext _ (hmem hnt) (-t)
    have hrange (z : ℝ) : z ∈ Ioo (z - ε) (z + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨g, hgf, _, hg⟩ := S.glue ⟨ht, hrange t⟩ hr.symm hf hright
    have hglue : -t ∈ Ioo (-b) (t + ε) ∩ Ioo (-t - ε) (-t + ε) :=
      ⟨⟨hnt.1, by linarith⟩, hrange (-t)⟩
    have hg' : ∀ u ∈ Ioo (-b) (t + ε), S.atTime g u := by
      intro u hu
      apply hg u
      rcases lt_or_ge u b with h | h
      · exact Or.inl ⟨hu.1, h⟩
      · exact Or.inr ⟨by linarith, hu.2⟩
    obtain ⟨w, hwg, _, hw⟩ := S.glue hglue ((hgf hnt).trans hl.symm) hg' hleft
    let c := t + ε
    have hBc : B < c := by linarith [le_max_right (b / 2) (b - ε / 4)]
    have hc : c ∈ D := by
      refine ⟨hB.trans hBc, w, (hwg ⟨h₀.1, by linarith⟩).trans ((hgf h₀).trans he), ?_⟩
      intro u hu
      apply hw u
      rcases lt_or_ge (-b) u with h | h
      · exact Or.inl ⟨h, hu.2⟩
      · exact Or.inr ⟨by dsimp [c] at hu; linarith [hu.1],
          by linarith⟩
    exact hBc.not_ge (le_csSup hb hc)
  have hex (t : ℝ) : ∃ b ∈ D, |t| < b := by
    by_contra! h
    exact hub ⟨|t|, fun _ hb => h _ hb⟩
  choose b hb hbt using hex
  choose f hf₀' hf using fun t => (hb t).2
  have h₀' (t : ℝ) : 0 ∈ Ioo (-(b t)) (b t) :=
    ⟨neg_lt_zero.mpr (hb t).1, (hb t).1⟩
  let F (t : ℝ) := f t t
  have agree (t : ℝ) : F =ᶠ[𝓝 t] f t := by
    have ht : t ∈ Ioo (-(b t)) (b t) := abs_lt.mp (hbt t)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hu' : u ∈ Ioo (-(b u)) (b u) := abs_lt.mp (hbt u)
    let a := max (-(b u)) (-(b t))
    let c := min (b u) (b t)
    have hsub₁ : Ioo a c ⊆ Ioo (-(b u)) (b u) := fun _ h =>
      ⟨(le_max_left _ _).trans_lt h.1, h.2.trans_le (min_le_left _ _)⟩
    have hsub₂ : Ioo a c ⊆ Ioo (-(b t)) (b t) := fun _ h =>
      ⟨(le_max_right _ _).trans_lt h.1, h.2.trans_le (min_le_right _ _)⟩
    exact S.unique (show 0 ∈ Ioo a c from
      ⟨max_lt (h₀' u).1 (h₀' t).1, lt_min (h₀' u).2 (h₀' t).2⟩)
      ((hf₀' u).trans (hf₀' t).symm)
      (fun r hr => hf u r (hsub₁ hr)) (fun r hr => hf t r (hsub₂ hr))
      (show u ∈ Ioo a c from ⟨max_lt hu'.1 hu.1, lt_min hu'.2 hu.2⟩)
  exact ⟨F, hf₀' 0, fun t => S.germ (agree t).symm (hf t t (abs_lt.mp (hbt t)))⟩

end PseudoRiemannian.Penrose.LocalSolution
