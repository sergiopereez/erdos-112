import Regular31

/-!
En orden 30, el núcleo de un vértice de grado diez tiene 19 elementos.
Un corte de 28 o 29 permite a lo sumo un vértice con tres contactos.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

theorem exceso30 {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 6)
    (hs : S.card = 5) (hx : X.card = 19) :
    (∑ w ∈ X, (D.degIn S w - 2)) + 28 ≤ D.between S X := by
  let Y := X.filter fun w => 2 < D.degIn S w
  have sub : X \ Y ⊆ X := sdiff_subset
  have cut := lemma2 ht hi (disjoint_of_subset_right sub hd)
    (by rw [hs]; exact hn.mono (union_subset_union (Subset.refl _) sub))
  have val (w : V) (hw : w ∈ Y) : D.degIn S w = (D.degIn S w - 2) + 2 :=
    (Nat.sub_add_cancel (Nat.le_of_lt (mem_filter.mp hw).2)).symm
  have part : D.between S (X \ Y) + D.between S Y = D.between S X :=
    sum_sdiff (show Y ⊆ X from filter_subset _ _)
  have size := card_sdiff_add_card_eq_card (show Y ⊆ X from filter_subset _ _)
  have count : (∑ w ∈ Y, (D.degIn S w - 2)) = ∑ w ∈ X, (D.degIn S w - 2) := by
    unfold Y
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> omega
  have byY : D.between S Y = (∑ w ∈ X, (D.degIn S w - 2)) + Y.card * 2 := by
    rw [between,sum_congr rfl val,sum_add_distrib,count,sum_const,smul_eq_mul]
  omega

private theorem castSuma30 (U : Finset V) (f : V → ℕ) :
    ((∑ w ∈ U, f w : ℕ) : ℤ) = ∑ w ∈ U, (f w : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, Nat.cast_add,ih]

theorem cuadrado30 {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 6)
    (hs : S.card = 5) (hx : X.card = 19) (hc : D.between S X ≤ 29)
    (i k : V → ℤ) (nn : ∀ w ∈ X, 0 ≤ i w ∧ 0 ≤ k w)
    (eq : ∀ w ∈ X, i w + k w = D.degIn S w)
    (sum : (∑ w ∈ X, i w) = 20)
    (ind : ∀ s ∈ S, D.IsIndep ((privados D S X s).filter fun w => i w = 0)) :
    20 + (∑ w ∈ X, k w) = (D.between S X : ℤ) ∧
    (∑ w ∈ X, ((i w)^2 - (k w)^2)) + 4 ≤ (D.between S X : ℤ) := by
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn S w = 1 then f w else 0
  let q (w : V) : ℕ := D.degIn S w - 2
  have cap (s : V) (h : s ∈ S) : (∑ w ∈ privados D S X s, f w) ≤ 1 := by
    have no := librePZ D hi hd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (ind s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul S (fun s => ∑ w ∈ privados D S X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 5 := by
    rw [← castSuma30]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 5 from h)
  have ext : (∑ w ∈ X, q w) + 28 ≤ D.between S X := exceso30 D ht hi hd hn hs hx
  have exz : (∑ w ∈ X, (q w : ℤ)) + 28 ≤ (D.between S X : ℤ) := by
    rw [← castSuma30]
    exact_mod_cast ext
  have both := sum_congr rfl eq
  rw [sum_add_distrib,sum,← castSuma30] at both
  change 20 + (∑ w ∈ X, k w) = (D.between S X : ℤ) at both
  have point (w : V) (hw : w ∈ X) :
      (i w)^2 - (k w)^2 ≤ i w + i w + i w - k w - 2 + (g w : ℤ) + (g w : ℤ) +
        (q w : ℤ) + (q w : ℤ) := by
    have pos : 1 ≤ D.degIn S w := by
      by_contra! h
      have ind : D.IsIndep (insert w S) := by
        apply isIndep_insert hi
        intro a ha aw
        have u : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
        exact (not_lt.mpr (card_pos.mpr ⟨a,u⟩)) h
      have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
      rw [card_insert_of_notMem (disjoint_right.mp hd hw), hs] at size
      omega
    have hiq : q w ≤ ∑ y ∈ X, q y := single_le_sum (fun y _ => Nat.zero_le _) hw
    have ii := nn w hw
    have e := eq w hw
    unfold q at hiq
    unfold q at ext
    have cases : D.degIn S w = 1 ∨ D.degIn S w = 2 ∨ D.degIn S w = 3 := by omega
    have mul : (i w)^2 - (k w)^2 = (i w + k w) * (i w - k w) := by ring
    rw [mul,e]
    rcases cases with a|a|a <;> unfold g f q <;> rw [a] <;> norm_num
    · split_ifs <;> omega
    · omega
    · omega
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib] at total
  conv_rhs at total =>
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum,sum_const,hx]
  norm_num at total
  exact ⟨both,by rw [sum_sub_distrib]; omega⟩

end K63.Puro.Red31

#print axioms K63.Puro.Red31.cuadrado30
