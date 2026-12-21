import Traza31

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

theorem parte (U : Finset V) {v : V} (hv : v ∈ U) (f : V → ℤ) :
    (∑ w ∈ U, f w) = f v + (∑ w ∈ D.nbIn U v, f w) + ∑ w ∈ D.nonIn U v, f w := by
  conv_rhs =>
    lhs; lhs
    rw [← sum_singleton f v,← show U.filter (fun x => x = v) = {v} by
      rw [filter_eq' U v];simp [hv]]
  simp only [nbIn,nonIn,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases eq : w = v
  · subst w; simp [D.not_adj_self]
  · by_cases edge : D.Adj w v <;> simp [eq,edge]

private theorem castSuma (U : Finset V) (f : V → ℕ) :
    ((∑ w ∈ U, f w : ℕ) : ℤ) = ∑ w ∈ U, (f w : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [sum_insert hx,sum_insert hx, Nat.cast_add,ih]

theorem unoDos {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 6)
    (hs : S.card = 5) (hx : X.card = 20) (hc : D.between S X = 30)
    (w : V) (hw : w ∈ X) : 1 ≤ D.degIn S w ∧ D.degIn S w ≤ 2 := by
  constructor
  · by_contra! h
    have ind : D.IsIndep (insert w S) := by
      apply isIndep_insert hi
      intro a ha aw
      have g : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
      exact (not_lt.mpr (card_pos.mpr ⟨a,g⟩)) h
    have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
    rw [card_insert_of_notMem (disjoint_right.mp hd hw), hs] at size
    omega
  · have cut := lemma2 ht hi (disjoint_of_subset_right (erase_subset w X) hd)
      (by rw [hs]; exact hn.mono (union_subset_union (Subset.refl _) (erase_subset w X)))
    rw [card_erase_of_mem hw,hx,hs] at cut
    have eq : D.between S (X.erase w) + D.degIn S w = 30 :=
      (sum_erase_add X (D.degIn S) hw).trans hc
    omega

theorem cuadrado {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 6)
    (hs : S.card = 5) (hx : X.card = 20) (hc : D.between S X = 30)
    (i k : V → ℤ) (nn : ∀ w ∈ X, 0 ≤ i w ∧ 0 ≤ k w)
    (eq : ∀ w ∈ X, i w + k w = D.degIn S w)
    (sum : (∑ w ∈ X, i w) = 20)
    (ind : ∀ s ∈ S, D.IsIndep ((privados D S X s).filter fun w => i w = 0)) :
    (∑ w ∈ X, k w) = 10 ∧ (∑ w ∈ X, ((i w)^2 - (k w)^2)) ≤ 20 := by
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn S w = 1 then f w else 0
  have cap (s : V) (h : s ∈ S) : (∑ w ∈ privados D S X s, f w) ≤ 1 := by
    have no := librePZ D hi hd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (ind s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul S (fun s => ∑ w ∈ privados D S X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 5 := by
    rw [← castSuma]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 5 from h)
  have both := sum_congr rfl eq
  rw [sum_add_distrib,sum,← castSuma] at both
  change 20 + (∑ w ∈ X, k w) = (D.between S X : ℤ) at both
  rw [hc] at both
  have t : (∑ w ∈ X, k w) = 10 := by omega
  have point (w : V) (hw : w ∈ X) :
      (i w)^2 - (k w)^2 ≤ i w + i w + i w - k w - 2 + (g w : ℤ) + (g w : ℤ) := by
    have q := unoDos D ht hi hd hn hs hx hc w hw
    have ii := nn w hw
    have e := eq w hw
    have cases : (i w = 0 ∧ k w = 1) ∨ (i w = 1 ∧ k w = 0) ∨
        (i w = 2 ∧ k w = 0) ∨ (i w = 1 ∧ k w = 1) ∨ (i w = 0 ∧ k w = 2) := by omega
    rcases cases with a|a|a|a|a <;> obtain ⟨u,v⟩ := a <;>
      rw [u,v] <;> unfold g f <;> split_ifs <;> norm_num
    omega
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib] at total
  conv_rhs at total =>
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum,t,sum_const,hx]
  norm_num at total
  exact ⟨t,by rw [sum_sub_distrib]; omega⟩
end K63.Puro.Red31

#print axioms K63.Puro.Red31.cuadrado
