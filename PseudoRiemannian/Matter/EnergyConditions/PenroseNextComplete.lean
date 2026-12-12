import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact-tail continuation

The continuation argument takes local solution germs with uniform local existence
near each initial point and uniqueness on open intervals.
-/

open Set Filter
open scoped Topology

namespace PseudoRiemannian.Penrose

/-- Local solution data for the continuation argument. The uniform existence
condition concerns arbitrarily small bounded intervals around each initial time. -/
structure LocalSolution (M : Type*) [TopologicalSpace M] where
  atTime : (ℝ → M) → ℝ → Prop
  germ : ∀ {f g t}, f =ᶠ[𝓝 t] g → atTime f t → atTime g t
  local_exists : ∀ x, ∃ ε > (0 : ℝ), ∃ U ∈ 𝓝 x,
    ∀ y ∈ U, ∀ t : ℝ, ∃ f, f t = y ∧ ∀ r ∈ Ioo (t - ε) (t + ε), atTime f r
  unique : ∀ {f g : ℝ → M} {a b t : ℝ}, t ∈ Ioo a b → f t = g t →
    (∀ r ∈ Ioo a b, atTime f r) → (∀ r ∈ Ioo a b, atTime g r) → EqOn f g (Ioo a b)

namespace LocalSolution

variable {M : Type*} [TopologicalSpace M] (S : LocalSolution M)

/-- Compact initial data have a common positive local existence radius. -/
theorem exists_uniform_radius {K : Set M} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ y ∈ K, ∀ t : ℝ, ∃ f, f t = y ∧
      ∀ r ∈ Ioo (t - ε) (t + ε), S.atTime f r := by
  let P (ε : ℝ) : Set M :=
    {y | ∀ t : ℝ, ∃ f, f t = y ∧ ∀ r ∈ Ioo (t - ε) (t + ε), S.atTime f r}
  let U (ε : Set.Ioi (0 : ℝ)) := interior (P ε)
  have hmono {a b : ℝ} (hab : a ≤ b) : P b ⊆ P a := by
    intro y hy t
    obtain ⟨f, hf, h⟩ := hy t
    exact ⟨f, hf, fun r hr => h r ⟨(sub_le_sub_left hab t).trans_lt hr.1,
      hr.2.trans_le (add_le_add_right hab t)⟩⟩
  let : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, by norm_num⟩⟩
  have hcover : K ⊆ ⋃ ε, U ε := by
    intro x _
    obtain ⟨ε, hε, V, hV, hv⟩ := S.local_exists x
    exact mem_iUnion.2 ⟨⟨ε, hε⟩, mem_interior_iff_mem_nhds.2 (mem_of_superset hV hv)⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro a b
    refine ⟨⟨min (a : ℝ) b, show 0 < min (a : ℝ) b from lt_min a.property b.property⟩, ?_, ?_⟩
    · exact interior_mono (hmono (min_le_left _ _))
    · exact interior_mono (hmono (min_le_right _ _))
  obtain ⟨ε, hε⟩ := hK.elim_directed_cover U (fun _ => isOpen_interior) hcover hdir
  exact ⟨ε, ε.property, fun y hy => interior_subset (hε hy)⟩

/-- Two interval solutions that meet at a common time extend to their union. -/
theorem glue {f g : ℝ → M} {a b c d t : ℝ} (ht : t ∈ Ioo a b ∩ Ioo c d)
    (he : f t = g t) (hf : ∀ r ∈ Ioo a b, S.atTime f r)
    (hg : ∀ r ∈ Ioo c d, S.atTime g r) :
    ∃ h, EqOn h f (Ioo a b) ∧ EqOn h g (Ioo c d) ∧
      ∀ r ∈ Ioo a b ∪ Ioo c d, S.atTime h r := by
  have hi : Ioo a b ∩ Ioo c d = Ioo (max a c) (min b d) := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
    tauto
  have hagree : EqOn f g (Ioo a b ∩ Ioo c d) := by
    rw [hi]
    exact S.unique (hi ▸ ht) he (fun r hr => hf r (hi.symm ▸ hr).1)
      (fun r hr => hg r (hi.symm ▸ hr).2)
  let h := (Ioo a b).piecewise f g
  have h₁ : EqOn h f (Ioo a b) := fun r hr => piecewise_eq_of_mem _ _ _ hr
  have h₂ : EqOn h g (Ioo c d) := by
    intro r hr
    by_cases ha : r ∈ Ioo a b
    · exact (h₁ ha).trans (hagree ⟨ha, hr⟩)
    · exact piecewise_eq_of_notMem _ _ _ ha
  refine ⟨h, h₁, h₂, fun r hr => ?_⟩
  rcases hr with hmem | hmem
  · exact S.germ (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) h₁.symm) (hf r hmem)
  · exact S.germ (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) h₂.symm) (hg r hmem)

/-- A solution confined to a compact set near its finite right endpoint
admits a solution on a strictly larger open interval. -/
theorem extend_right {f : ℝ → M} {a b k : ℝ} {K : Set M} (hab : a < b) (hkb : k < b)
    (hf : ∀ r ∈ Ioo a b, S.atTime f r) (hK : IsCompact K)
    (htail : MapsTo f (Ioo (max a k) b) K) :
    ∃ b' > b, ∃ h, EqOn h f (Ioo a b) ∧ ∀ r ∈ Ioo a b', S.atTime h r := by
  obtain ⟨ε, hε, hex⟩ := S.exists_uniform_radius hK
  obtain ⟨t, ht, htb⟩ := exists_between (max_lt (max_lt hab hkb) (by linarith : b - ε < b))
  have hta : max a k < t := (le_max_left _ _).trans_lt ht
  obtain ⟨g, he, hg⟩ := hex _ (htail ⟨hta, htb⟩) t
  have hit : t ∈ Ioo a b ∩ Ioo (t - ε) (t + ε) :=
    ⟨⟨(le_max_left _ _).trans_lt hta, htb⟩, by constructor <;> linarith⟩
  obtain ⟨h, h₁, _, hs⟩ := S.glue hit he.symm hf hg
  have hb' : b < t + ε := by linarith [lt_of_le_of_lt (le_max_right (max a k) (b - ε)) ht]
  refine ⟨t + ε, hb', h, h₁, fun r hr => hs r ?_⟩
  rcases lt_or_ge r b with hlt | hge
  · exact Or.inl ⟨hr.1, hlt⟩
  · exact Or.inr ⟨(hit.2.1.trans htb).trans_le hge, hr.2⟩

/-- A solution confined to a compact set near its finite left endpoint
admits a solution on a strictly larger open interval. -/
theorem extend_left {f : ℝ → M} {a b k : ℝ} {K : Set M} (hab : a < b) (hak : a < k)
    (hf : ∀ r ∈ Ioo a b, S.atTime f r) (hK : IsCompact K)
    (htail : MapsTo f (Ioo a (min b k)) K) :
    ∃ a' < a, ∃ h, EqOn h f (Ioo a b) ∧ ∀ r ∈ Ioo a' b, S.atTime h r := by
  obtain ⟨ε, hε, hex⟩ := S.exists_uniform_radius hK
  obtain ⟨t, hat, ht⟩ := exists_between (lt_min (lt_min hab hak) (by linarith : a < a + ε))
  have htb : t < min b k := ht.trans_le (min_le_left _ _)
  obtain ⟨g, he, hg⟩ := hex _ (htail ⟨hat, htb⟩) t
  have hit : t ∈ Ioo a b ∩ Ioo (t - ε) (t + ε) :=
    ⟨⟨hat, htb.trans_le (min_le_left _ _)⟩, by constructor <;> linarith⟩
  obtain ⟨h, h₁, _, hs⟩ := S.glue hit he.symm hf hg
  have ha' : t - ε < a := by linarith [lt_of_lt_of_le ht (min_le_right (min b k) (a + ε))]
  refine ⟨t - ε, ha', h, h₁, fun r hr => hs r ?_⟩
  rcases lt_or_ge a r with hlt | hge
  · exact Or.inl ⟨hlt, hr.2⟩
  · exact Or.inr ⟨hr.1, hge.trans_lt (hat.trans hit.2.2)⟩

/-- Continuation to the right also works on an open domain with no lower bound. -/
theorem extend_open_right {f : ℝ → M} {D : Set ℝ} {k b : ℝ} {K : Set M}
    (hkb : k < b) (hD : IsOpen D) (hsub : Ioo k b ⊆ D) (hbound : D ⊆ Iio b)
    (hf : ∀ r ∈ D, S.atTime f r) (hK : IsCompact K) (htail : MapsTo f (Ioo k b) K) :
    ∃ b' > b, ∃ h, EqOn h f D ∧ ∀ r ∈ D ∪ Ioo k b', S.atTime h r := by
  classical
  obtain ⟨b', hb', g, hgf, hg⟩ := S.extend_right hkb hkb (fun r hr => hf r (hsub hr)) hK
    (by simpa using htail)
  let h := D.piecewise f g
  have h₁ : EqOn h f D := fun r hr => piecewise_eq_of_mem _ _ _ hr
  have h₂ : EqOn h g (Ioo k b') := by
    intro r hr
    by_cases hd : r ∈ D
    · exact (h₁ hd).trans (hgf ⟨hr.1, hbound hd⟩).symm
    · exact piecewise_eq_of_notMem _ _ _ hd
  refine ⟨b', hb', h, h₁, fun r hr => ?_⟩
  rcases hr with hd | hmem
  · exact S.germ (Filter.mem_of_superset (hD.mem_nhds hd) h₁.symm) (hf r hd)
  · exact S.germ (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) h₂.symm) (hg r hmem)

/-- Continuation to the left also works on an open domain with no upper bound. -/
theorem extend_open_left {f : ℝ → M} {D : Set ℝ} {a k : ℝ} {K : Set M}
    (hak : a < k) (hD : IsOpen D) (hsub : Ioo a k ⊆ D) (hbound : D ⊆ Ioi a)
    (hf : ∀ r ∈ D, S.atTime f r) (hK : IsCompact K) (htail : MapsTo f (Ioo a k) K) :
    ∃ a' < a, ∃ h, EqOn h f D ∧ ∀ r ∈ D ∪ Ioo a' k, S.atTime h r := by
  classical
  obtain ⟨a', ha', g, hgf, hg⟩ := S.extend_left hak hak (fun r hr => hf r (hsub hr)) hK
    (by simpa using htail)
  let h := D.piecewise f g
  have h₁ : EqOn h f D := fun r hr => piecewise_eq_of_mem _ _ _ hr
  have h₂ : EqOn h g (Ioo a' k) := by
    intro r hr
    by_cases hd : r ∈ D
    · exact (h₁ hd).trans (hgf ⟨hbound hd, hr.2⟩).symm
    · exact piecewise_eq_of_notMem _ _ _ hd
  refine ⟨a', ha', h, h₁, fun r hr => ?_⟩
  rcases hr with hd | hmem
  · exact S.germ (Filter.mem_of_superset (hD.mem_nhds hd) h₁.symm) (hf r hd)
  · exact S.germ (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) h₂.symm) (hg r hmem)

end LocalSolution

end PseudoRiemannian.Penrose
