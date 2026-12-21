import Defecto30

/-!
En un par no adyacente puede haber como máximo seis contactos comunes.
Por eso, si un semivecindario interviene cuatro o cinco veces, la mitad del cuadrado
de la diferencia entre salidas y entradas comunes acota el exceso sobre la
cota lineal. La suma de estos cuadrados ya figura en la identidad de traza.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

theorem zfactorM (U : Finset V) (f : V → ℤ) (a : ℤ) :
    (∑ x ∈ U, a*f x) = a * ∑ x ∈ U, f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, mul_add,ih]

theorem castSumaM (U : Finset V) (f : V → ℕ) :
    ((∑ w ∈ U, f w : ℕ) : ℤ) = ∑ w ∈ U, (f w : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, Nat.cast_add,ih]

theorem excesoM {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 6)
    (hs : S.card = 5) :
    (∑ w ∈ X, (D.degIn S w - 2)) + 2*X.card ≤ D.between S X + 10 := by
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

private theorem afinado (a b j : ℤ) (n : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = n) (pos : 1 ≤ n) (cap : n ≤ 5)
    (op : a+b+j ≤ 6) :
    2*(a^2 - b^2) ≤ 2*(3*a - b - 2 +
      2*((if n = 1 then (if a = 0 then 1 else 0) else 0 : ℕ) : ℤ) +
      2*((n - 2 : ℕ):ℤ)) + (a-j)^2 := by
  have eq : a^2-b^2 = 3*a-b-2 + (a+b-2)*(a-b-1) := by ring
  have nn := sq_nonneg (a-j)
  by_cases h : n = 1
  · have c : a = 0 ∨ a = 1 := by omega
    rcases c with u|u
    · have v : b = 1 := by omega
      rw [u,v,h]
      norm_num
      exact sq_nonneg _
    · have v : b = 0 := by omega
      rw [u,v,h]
      norm_num
      have := sq_nonneg (1-j)
      omega
  · have val : ((n-2:ℕ):ℤ) = a+b-2 := by omega
    rw [eq,ite_eq_right h,val]
    by_cases small : a-b ≤ 3
    · have w := mul_le_mul_of_nonneg_left (show a-b-1 ≤ 2 by omega) (show 0 ≤ a+b-2 by omega)
      rw [mul_comm _ (2:ℤ)] at w
      omega
    · have v : b = 0 := by omega
      have c : a = 4 ∨ a = 5 := by omega
      have low := mul_le_mul_of_nonneg_left (show 2 ≤ a-j by omega) (show 0 ≤ a-j by omega)
      rcases c with u|u
      · have : 4 ≤ (a-j)^2 := by nlinarith only [low,show 2 ≤ a-j by omega]
        rw [u] at this
        rw [u,v]
        norm_num
        omega
      · have : 16 ≤ (a-j)^2 := by nlinarith only [show 4 ≤ a-j by omega]
        rw [u] at this
        rw [u,v]
        norm_num
        omega
theorem cincoAfinado {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 6)
    (hs : S.card = 5)
    (i k j : V → ℤ) (op : ∀ w ∈ X, i w + k w + j w ≤ 6)
    (nn : ∀ w ∈ X, 0 ≤ i w ∧ 0 ≤ k w)
    (eq : ∀ w ∈ X, i w + k w = D.degIn S w)
    (ind : ∀ s ∈ S, D.IsIndep ((privados D S X s).filter fun w => i w = 0)) :
    2*(∑ w ∈ X, ((i w)^2 - (k w)^2)) ≤
      2*(4*(∑ w ∈ X, i w) + (D.between S X:ℤ) + 30 - 6*(X.card:ℤ)) +
      (∑ w ∈ X, (i w - j w)^2) := by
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
    rw [← castSumaM]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 5 from h)
  have ext : (∑ w ∈ X, q w) + 2*X.card ≤ D.between S X + 10 := excesoM D ht hi hd hn hs
  have exz : (∑ w ∈ X, (q w : ℤ)) + 2*(X.card:ℤ) ≤ (D.between S X : ℤ) + 10 := by
    rw [← castSumaM]
    exact_mod_cast ext
  have both := sum_congr rfl eq
  rw [sum_add_distrib,← castSumaM] at both
  change (∑ w ∈ X, i w) + (∑ w ∈ X, k w) = (D.between S X : ℤ) at both
  have point (w : V) (hw : w ∈ X) :
      2*((i w)^2 - (k w)^2) ≤ 2*(3*i w - k w - 2 + 2*(g w : ℤ) + 2*(q w : ℤ)) +
      (i w-j w)^2 := by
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
    have cap : D.degIn S w ≤ S.card := card_le_card (filter_subset _ _)
    exact afinado _ _ _ _ (nn w hw).1 (nn w hw).2 (eq w hw) pos (by omega) (op w hw)
  have total := sum_le_sum point
  rw [zfactorM,sum_add_distrib,zfactorM] at total
  conv_rhs at total =>
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,zfactorM,
      sum_const,nsmul_eq_mul,zfactorM,zfactorM]
  omega

end K63.Puro.Red31

#print axioms K63.Puro.Red31.cincoAfinado
