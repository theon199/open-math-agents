import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1
import Mathlib

-- Port of proofs/Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H1.lean (original proof credit: weed1231)
-- onto the identical hypothesis statement of reduction Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1
-- (step H1). The main proof is unchanged; the two helper lemmas it used from ancestor reductions of the
-- original chain (card_le_maxCard, isAPOfLengthFree_iff) are inlined here verbatim because the target
-- reduction chain does not define them.

namespace OMAPort142R4

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

lemma isAPOfLengthFree_iff {A : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end OMAPort142R4

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1.H1 := by
  classical
  intro k m hk hm E hE
  letI : NeZero m := ⟨by omega⟩
  let S : Finset ℕ := E.image (fun z => z.val + 1)
  have hinj : Function.Injective (fun z : ZMod m => z.val + 1) := by
    intro x y hxy
    exact ZMod.val_injective m (Nat.add_right_cancel hxy)
  have hcard : S.card = E.card := Finset.card_image_of_injective _ hinj
  have hsub : S ⊆ Finset.Icc 1 m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hv := z.val_lt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (OMAPort142R4.isAPOfLengthFree_iff hk).2
    rintro ⟨a, d, hd, hterms⟩
    have h0 := Finset.mem_Icc.mp (hsub (hterms 0 (by omega)))
    have h1 := Finset.mem_Icc.mp (hsub (hterms 1 (by omega)))
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hdm : d < m := by omega
    have hdZ : (d : ZMod m) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hdm] at hv
      simp only [ZMod.val_zero] at hv
      omega
    apply hE
    refine ⟨(a : ZMod m) - 1, (d : ZMod m), hdZ, ?_⟩
    intro i hi
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (hterms i hi)
    have heZ : z + 1 = (a : ZMod m) + (i : ZMod m) * (d : ZMod m) := by
      have he' := congrArg (fun x : ℕ => (x : ZMod m)) he
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val] using he'
    have hz' : (a : ZMod m) - 1 + (i : ZMod m) * (d : ZMod m) = z := by
      linear_combination -heZ
    rwa [hz']
  rw [← hcard]
  exact OMAPort142R4.card_le_maxCard hsub hfree
