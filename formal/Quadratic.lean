/-
  Cota cuadrática explícita sin catálogos para el problema de Erdős y Rado.
  El argumento de vecinos privados se generaliza desde Cortes.lean.
-/
import Cortes

namespace K63.Direct
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

private theorem privateAll {p r : ℕ} {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (p+1)) (hsize : S.card + r = p)
    (hpos : ∀ y ∈ X, 1 ≤ D.degIn S y) :
    2*X.card ≤ D.between S X + (2*(r+1))*S.card := by
  let P (s : V) := X.filter fun y => D.degIn S y = 1 ∧ D.Adj s y
  have bound (s : V) (hs : s ∈ S) {T : Finset V} (hT : T ⊆ P s)
      (hInd : D.IsIndep T) : T.card ≤ r + 1 := by
    have hTX : T ⊆ X := hT.trans (filter_subset _ _)
    have hdis := Finset.disjoint_of_subset_left (erase_subset s S)
      (Finset.disjoint_of_subset_right hTX hd)
    have no : ∀ a ∈ S.erase s, ∀ b ∈ T, ¬ D.Adj a b := by
      intro a ha b hb hab
      obtain ⟨hne,hsa⟩ := mem_erase.mp ha
      obtain ⟨_,h1,hsb⟩ := mem_filter.mp (hT hb)
      obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h1
      have hqa : a ∈ D.nbIn S b := mem_nbIn.mpr ⟨hsa,hab⟩
      have hqs : s ∈ D.nbIn S b := mem_nbIn.mpr ⟨hs,hsb⟩
      rw [hq,mem_singleton] at hqa hqs
      exact hne (hqa.trans hqs.symm)
    have hst : D.IsIndep (S.erase s ∪ T) := by
      intro a ha b hb hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
      · exact no a ha b hb (Or.inl hab)
      · exact no b hb a ha (Or.inr hab)
      · exact hInd a ha b hb hab
    have hc := hn.card_lt (Finset.union_subset_union (erase_subset s S) hTX) hst
    rw [card_union_of_disjoint hdis,card_erase_of_mem hs] at hc
    omega
  have hP (s : V) (hs : s ∈ S) : (P s).card ≤ 2 * (r+1) := by
    have a := bound s hs (D.outIn_subset (P s) s) (isIndep_outIn ht _ _)
    have b := bound s hs (D.inIn_subset (P s) s) (isIndep_inIn ht _ _)
    have heq : D.degIn (P s) s = (P s).card := by
      unfold degIn nbIn
      rw [filter_true_of_mem]
      exact fun y hy => (D.adj_comm s y).mp (mem_filter.mp hy).2.2
    rw [D.degIn_eq] at heq
    omega
  have hone : (X.filter fun y => D.degIn S y = 1).card ≤ (2*(r+1)) * S.card := by
    have hsub : (X.filter fun y => D.degIn S y = 1) ⊆ S.biUnion P := by
      intro y hy
      obtain ⟨hyI, hy1⟩ := Finset.mem_filter.1 hy
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hy1
      have ha' : a ∈ D.nbIn S y := by rw [ha]; exact Finset.mem_singleton_self a
      exact Finset.mem_biUnion.2
        ⟨a, (mem_nbIn.1 ha').1, Finset.mem_filter.2 ⟨hyI, hy1, (mem_nbIn.1 ha').2⟩⟩
    calc (X.filter fun y => D.degIn S y = 1).card
        ≤ (S.biUnion P).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ S, (P s).card := Finset.card_biUnion_le
      _ ≤ S.card • (2*(r+1)) := Finset.sum_le_card_nsmul _ _ _ hP
      _ = (2*(r+1)) * S.card := by rw [smul_eq_mul, mul_comm]
  have hsum : X.card • 2 ≤ ∑ y ∈ X, (D.degIn S y + if D.degIn S y = 1 then 1 else 0) :=
    Finset.card_nsmul_le_sum _ _ _ fun y hy => by
      have := hpos y hy
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, smul_eq_mul] at hsum
  unfold between
  omega


/-- Corte para cualquier conjunto independiente S en un grafo sin I_(p+1),
si el otro lado X tampoco contiene I_p. Se amplía S con vértices sin contacto
hasta que sea maximal en S ∪ X. -/
theorem wide_cut {p r : ℕ} {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (p+1)) (hx : D.NoIndepIn X p)
    (hsize : S.card + r = p) :
    2 * X.card ≤ D.between S X + 2 * p * (r+1) := by
  induction r generalizing S X with
  | zero =>
    simp only [Nat.add_zero] at hsize
    subst p
    have := lemma2 ht hi hd hn
    omega
  | succ r ih =>
    by_cases hpos : ∀ y ∈ X, 1 ≤ D.degIn S y
    · have hpriv := privateAll D ht hi hd hn hsize hpos
      have h := Nat.mul_le_mul_right (r+1+1) (show S.card ≤ p by omega)
      nlinarith only [hpriv,h]
    push Not at hpos
    obtain ⟨y,hy,hz⟩ := hpos
    have hsy : ∀ s ∈ S, ¬ D.Adj s y := by
      intro s hs hadj
      have hh : s ∈ D.nbIn S y := mem_nbIn.mpr ⟨hs,hadj⟩
      have hc := Finset.card_pos.mpr (show (D.nbIn S y).Nonempty from ⟨_,hh⟩)
      unfold degIn at hz
      omega
    have hyS := Finset.disjoint_right.mp hd hy
    have hdis : Disjoint (insert y S) (X.erase y) := by
      simp only [disjoint_left,mem_insert,mem_erase]
      rintro u (rfl|h) hu
      · exact hu.1 rfl
      · exact disjoint_left.mp hd h hu.2
    have hc := card_insert_of_notMem hyS
    have hcut := ih (isIndep_insert hi hsy) hdis (hn.mono (by
      intro u hu
      simp only [mem_union,mem_insert,mem_erase] at hu ⊢
      rcases hu with (rfl|h)|h
      · exact Or.inr hy
      · exact Or.inl h
      · exact Or.inr h.2)) (hx.mono (erase_subset _ _)) (by omega)
    rw [card_erase_of_mem hy] at hcut
    have dd : D.degIn X y + 2 ≤ 2*p := by
      have a := hx.card_lt (D.outIn_subset X y) (isIndep_outIn ht _ _)
      have b := hx.card_lt (D.inIn_subset X y) (isIndep_inIn ht _ _)
      rw [D.degIn_eq]
      omega
    have he : D.between (insert y S) (X.erase y) ≤ D.between S X + D.degIn X y := by
      rw [Puro.symm D (insert y S),Puro.symm D S]
      unfold between
      rw [sum_insert hyS,add_comm]
      have mono : ∀ u, D.degIn (X.erase y) u ≤ D.degIn X u :=
        fun u => card_le_card (filter_subset_filter _ (erase_subset _ _))
      exact Nat.add_le_add (sum_le_sum fun u _ => mono u) (mono y)
    have := card_pos.mpr (show X.Nonempty from ⟨_,hy⟩)
    rw [Nat.mul_add (2 * p) (r+1) 1,Nat.mul_one]
    omega

end K63.Direct
