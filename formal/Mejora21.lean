import Veintidos
import Direct7

/-!
Cotas para cinco independientes. El análisis local del grado seis se
comparte entre los órdenes 20 y 21.
-/
namespace K63.Puro
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

/-- Para los grados mínimos impares basta estudiar el mayor de ambos lados. -/
theorem oddSmall5 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    {v : V} (hv : v ∈ U) (hmin : ∀ x ∈ U, D.degIn U v ≤ D.degIn U x)
    {L : ℕ} (case : (U.card = 20 ∧ D.degIn U v = 5 ∧ L = 66) ∨
                  (U.card = 21 ∧ D.degIn U v = 7 ∧ L = 76)) :
    L ≤ D.arcsIn U := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨h1,h2,_,h4⟩ := local_bounds ht hn forces_4_15 hv
  change A.card ≤ 4 at h1
  change B.card ≤ 4 at h2
  change U.card = 1 + A.card + B.card + X.card at h4
  have hd : D.degIn U v = A.card + B.card := D.degIn_eq U v
  have hno : D.NoIndepIn X 4 := hn.nonIn hv
  have den13 := density13 D X ht hno
  have den14 := density14 D X ht hno
  have side (S T : Finset V) (hs : S ⊆ U) (ht' : T ⊆ U)
      (hi : D.IsIndep S) (hdis : Disjoint S X)
      (hbig : T.card ≤ S.card) (hs4 : S.card ≤ 4)
      (hdst : S.card + T.card = D.degIn U v)
      (hcost : D.arcsIn U = D.arcsIn X + S.card + D.between S X +
        (∑ x ∈ T, D.degIn U x)) : L ≤ D.arcsIn U := by
    have hu : D.NoIndepIn (S ∪ X) 5 :=
      hn.mono (Finset.union_subset hs (D.nonIn_subset U v))
    have c4 (h : S.card = 4) : 2*X.card ≤ D.between S X + 8 := by
      have := lemma2 ht hi hdis (by rw [h]; exact hu)
      omega
    have c3 (h : S.card = 3) : 2*X.card ≤ D.between S X + 16 := by
      have := cut_near D ht hi hdis (by rw [h]; exact hu) (by rw [h]; exact hno)
      omega
    have hsum (d : ℕ) (h : D.degIn U v = d) : T.card * d ≤ ∑ x ∈ T, D.degIn U x := by
      rw [← h, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun x hx => hmin x (ht' hx))
    have h5 := hsum 5
    have h7 := hsum 7
    omega
  obtain ⟨ha,hb⟩ := cost D hv ht
  rcases Nat.le_total B.card A.card with h | h
  · exact side A B (D.outIn_subset U v) (D.inIn_subset U v)
      (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v) h h1 hd.symm ha
  · exact side B A (D.inIn_subset U v) (D.outIn_subset U v)
      (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v) h h2 (by omega) hb

/-- El vértice de grado seis tiene dos lados de tres. Cada uno tiene un
exceso de grado de a lo sumo uno respecto del mínimo. -/
theorem lowSmall5 {U : Finset V} (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 5) {L : ℕ}
    (hu : (U.card = 20 ∧ L = 64) ∨ (U.card = 21 ∧ L = 74))
    (he : D.arcsIn U ≤ L+1)
    (hmin : ∀ x ∈ U, 6 ≤ D.degIn U x) {v : V} (hv : v ∈ U)
    (hd : D.degIn U v = 6) :
    2*L + D.degIn (U \ (U.filter fun x => D.degIn U x = 6)) v ≤ 2 * D.arcsIn U ∧
    ∀ x ∈ U, D.Adj x v → D.degIn U x ≤ 7 := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨h1,h2,_,h4⟩ := local_bounds ht hn forces_4_15 hv
  change A.card ≤ 4 at h1
  change B.card ≤ 4 at h2
  change U.card = 1 + A.card + B.card + X.card at h4
  rw [D.degIn_eq] at hd
  change A.card + B.card = 6 at hd
  have hno : D.NoIndepIn X 4 := hn.nonIn hv
  have hden : L ≤ D.arcsIn X + 2*X.card + 5 := by
    have h13 := density13 D X ht hno
    have h14 := density14 D X ht hno
    omega
  obtain ⟨ha,hb⟩ := cost D hv ht
  change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) at ha
  change D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x) at hb
  have lo (S : Finset V) (hS : S ⊆ U) :
      6*S.card + (S.filter fun x => D.degIn U x ≠ 6).card ≤ ∑ x ∈ S, D.degIn U x := by
    have hh : ∑ x ∈ S, (6 + if D.degIn U x ≠ 6 then 1 else 0) ≤ ∑ x ∈ S, D.degIn U x :=
      Finset.sum_le_sum fun x hx => by have := hmin x (hS hx); split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm,
       ← Finset.card_filter] at hh
    exact hh
  have la := lo A (D.outIn_subset U v)
  have lb := lo B (D.inIn_subset U v)
  have cut (S : Finset V) (hS : S ⊆ U) (hi : D.IsIndep S) (hdis : Disjoint S X) :
      (S.card = 4 → 2*X.card ≤ D.between S X + 8) ∧ (S.card = 3 → 2*X.card ≤ D.between S X + 16) := by
    have hn' := hn.mono (Finset.union_subset hS (D.nonIn_subset U v))
    constructor
    · intro h
      have := lemma2 ht hi hdis (by rw [h]; exact hn')
      omega
    · intro h
      have := cut_near D ht hi hdis (by rw [h]; exact hn') (by rw [h]; exact hno)
      omega
  obtain ⟨a4,a3⟩ := cut A (D.outIn_subset U v) (isIndep_outIn ht _ _) (D.disjoint_outIn_nonIn U v)
  obtain ⟨b4,b3⟩ := cut B (D.inIn_subset U v) (isIndep_inIn ht _ _) (D.disjoint_inIn_nonIn U v)
  have hA : A.card = 3 := by omega
  have hB : B.card = 3 := by omega
  constructor
  · have hsub : D.nbIn (U \ (U.filter fun x => D.degIn U x = 6)) v ⊆
        (A.filter fun x => D.degIn U x ≠ 6) ∪ (B.filter fun x => D.degIn U x ≠ 6) := by
      intro x hx
      obtain ⟨hx',hxv⟩ := mem_nbIn.mp hx
      obtain ⟨hxU,hxL⟩ := Finset.mem_sdiff.mp hx'
      have hne : D.degIn U x ≠ 6 := fun h => hxL (Finset.mem_filter.mpr ⟨hxU,h⟩)
      rcases hxv with h | h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_inIn.mpr ⟨hxU,h⟩,hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_outIn.mpr ⟨hxU,h⟩,hne⟩)
    have hhigh := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    change 2*L + (D.nbIn (U \ (U.filter fun x => D.degIn U x = 6)) v).card ≤ 2 * D.arcsIn U
    omega
  
  · intro x hx h
    have aux (S : Finset V) (hS : S ⊆ U) (hs : S.card = 3) (hxS : x ∈ S)
        (hsum : ∑ y ∈ S, D.degIn U y ≤ 19) : D.degIn U x ≤ 7 := by
      have hh := Finset.card_nsmul_le_sum (S.erase x) (D.degIn U) 6
        (fun y hy => hmin y (hS (Finset.mem_of_mem_erase hy)))
      rw [smul_eq_mul,card_erase_of_mem hxS,hs] at hh
      rw [← Finset.add_sum_erase S (D.degIn U) hxS] at hsum
      change 2 * 6 ≤ ∑ y ∈ S.erase x, D.degIn U y at hh
      omega
    rcases h with h | h
    · exact aux B (D.inIn_subset U v) hB (mem_inIn.mpr ⟨hx,h⟩) (by omega)
    · exact aux A (D.outIn_subset U v) hA (mem_outIn.mpr ⟨hx,h⟩) (by omega)

/-- Cota de densidad de un conjunto de 21 vértices sin cinco independientes. -/
theorem mejora21 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 21) : 76 ≤ D.arcsIn U := by
  by_contra! he
  let L := U.filter fun x => D.degIn U x = 6
  let H := U \ L
  have hL : L ⊆ U := Finset.filter_subset _ _
  have bound (x : V) (hx : x ∈ U) : 6 ≤ D.degIn U x ∧ D.degIn U x ≤ 8 := by
    obtain ⟨h1,h2,h3,h4⟩ := local_bounds ht hn forces_4_15 hx
    rw [D.degIn_eq]
    omega
  have eqL (x : V) (hx : x ∈ L) : D.degIn U x = 6 := (Finset.mem_filter.mp hx).2
  have hmin (x : V) (hx : x ∈ U) := (bound x hx).1
  have boundH (x : V) (hx : x ∈ H) : 7 ≤ D.degIn U x ∧ D.degIn U x ≤ 8 := by
    obtain ⟨hxU,hxL⟩ := Finset.mem_sdiff.mp hx
    have hne : D.degIn U x ≠ 6 := fun h => hxL (Finset.mem_filter.mpr ⟨hxU,h⟩)
    have := bound x hxU
    omega
  have total : H.card + L.card = 21 := (Finset.card_sdiff_add_card_eq_card hL).trans hu
  have sum : H.sum (D.degIn U) + L.card * 6 = 2 * D.arcsIn U := by
    have hsum := Finset.sum_sdiff (f := D.degIn U) hL
    rw [Finset.sum_congr rfl eqL, Finset.sum_const, smul_eq_mul] at hsum
    exact hsum.trans (D.between_self U)
  have hlo := Finset.card_nsmul_le_sum H (D.degIn U) 7 (fun x hx => (boundH x hx).1)
  have hhi := Finset.sum_le_card_nsmul H (D.degIn U) 8 (fun x hx => (boundH x hx).2)
  rw [smul_eq_mul] at hlo hhi
  have hpos : 0 < L.card := by
    by_contra! hz
    have hall : ∀ x ∈ U, 7 ≤ D.degIn U x := by
      intro x hx
      have hxL : x ∉ L := fun h => by have := card_pos.mpr (show L.Nonempty from ⟨x,h⟩); omega
      exact (boundH x (mem_sdiff.mpr ⟨hx,hxL⟩)).1
    have eight : ∀ x ∈ U, 8 ≤ D.degIn U x := by
      intro x hx
      have h7 := hall x hx
      by_contra! h
      have hmin' : ∀ y ∈ U, D.degIn U x ≤ D.degIn U y :=
        fun y hy => by have := hall y hy; omega
      have := oddSmall5 D ht hn hx hmin' (L:=76) (Or.inr ⟨hu, by omega,rfl⟩)
      omega
    have hh : U.card • 8 ≤ D.between U U := card_nsmul_le_sum _ _ _ eight
    rw [smul_eq_mul,hu,D.between_self] at hh
    omega
  have localH (x : V) (hx : x ∈ L) : 148 + D.degIn H x ≤ 2 * D.arcsIn U :=
    (lowSmall5 D ht hn (Or.inr ⟨hu,rfl⟩ : (U.card = 20 ∧ 74 = 64) ∨ (U.card = 21 ∧ 74 = 74)) (by omega) hmin (hL hx) (eqL x hx)).1
  have htwo (x : V) (hx : x ∈ L) : D.degIn H x ≤ 2 := by
    have := localH x hx
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have hvH := localH v hv
  have low : 4 ≤ L.card := by
    have hsub : D.nbIn U v ⊆ L ∪ D.nbIn H v := by
      intro y hy
      obtain ⟨hyU,hyv⟩ := mem_nbIn.mp hy
      by_cases hyL : y ∈ L
      · exact Finset.mem_union_left _ hyL
      · exact Finset.mem_union_right _ (mem_nbIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hyU,hyL⟩,hyv⟩)
    have h := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    change D.degIn U v ≤ L.card + D.degIn H v at h
    have := eqL v hv
    omega
  by_cases h8 : L.card ≤ 8
  · exact bloc D ht hn L hL (by decide : 2+3=5) forces_2_4 forces_3_9 (by omega)
      (by change 9+2*2 ≤ H.card; omega) htwo

  exact bloc D ht hn L hL (by decide : 3+2=5) forces_3_9 forces_2_4 (by omega)
    (by change 4+3*2 ≤ H.card; omega) htwo

end K63.Puro

#print axioms K63.Puro.mejora21
