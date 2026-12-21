/-
  En un grafo de orden 21 con independencia a lo sumo cuatro y sin triángulo
  transitivo, hay al menos 74 arcos. No se usa un catálogo de grafos.
-/
import Cortes

namespace K63.Puro

open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

/-- Se toman a vértices independientes en L y luego b fuera de L, evitando
los vecinos del primer grupo. -/
theorem bloc {U : Finset V} {n : ℕ} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U n)
    (L : Finset V) (hL : L ⊆ U) {a b k l t : ℕ}
    (hs : a + b = n) (ha : Forces a k) (hb : Forces b l)
    (hk : k ≤ L.card) (hl : l + a*t ≤ (U \ L).card)
    (hc : ∀ v ∈ L, D.degIn (U \ L) v ≤ t) : False := by
  obtain ⟨S,hSL,hnum,hi⟩ := (ha.exists_of_card_le D hk).resolve_left ht
  let J := U \ L
  let bad := S.biUnion (D.nbIn J)
  have hbad : bad.card ≤ a*t := by
    refine le_trans Finset.card_biUnion_le ?_
    have hsum := Finset.sum_le_card_nsmul S (D.degIn J) t (fun v hv => hc v (hSL hv))
    rw [smul_eq_mul,hnum] at hsum
    exact hsum
  have hN : l ≤ (J \ bad).card := by
    change l + a*t ≤ J.card at hl
    have := Finset.le_card_sdiff bad J
    omega
  obtain ⟨T,hT,hm,htI⟩ := (hb.exists_of_card_le D hN).resolve_left ht
  have hTJ : T ⊆ J := hT.trans Finset.sdiff_subset
  have hd : Disjoint S T := by
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp (hTJ hy)).2 (hSL hx)
  have hno : ∀ x ∈ S, ∀ y ∈ T, ¬ D.Adj y x := by
    intro x hx y hy hadj
    obtain ⟨hyJ,hyb⟩ := Finset.mem_sdiff.mp (hT hy)
    exact hyb (Finset.mem_biUnion.mpr ⟨x,hx,mem_nbIn.mpr ⟨hyJ,hadj⟩⟩)
  apply hn (S ∪ T) (Finset.union_subset (hSL.trans hL) (hTJ.trans Finset.sdiff_subset))
    (by rw [Finset.card_union_of_disjoint hd,hnum,hm,hs])
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · exact hi x hx y hy hxy
  · exact hno x hx y hy (Or.inr hxy)
  · exact hno y hy x hx (Or.inl hxy)
  · exact htI x hx y hy hxy

/-- Grado seis obliga a un núcleo de orden catorce. Cada uno de los dos
lados del vecindario contiene a lo sumo e(U)−72 vértices de grado alto. -/
private theorem low21 {U : Finset V} (ht : ¬ D.HasTT)
    (hn : D.NoIndepIn U 5) (hu : U.card = 21) (he : D.arcsIn U ≤ 73)
    (hmin : ∀ x ∈ U, 6 ≤ D.degIn U x) {v : V} (hv : v ∈ U)
    (hd : D.degIn U v = 6) :
    144 + D.degIn (U \ (U.filter fun x => D.degIn U x = 6)) v ≤ 2 * D.arcsIn U := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨h1,h2,_,h4⟩ := local_bounds ht hn forces_4_15 hv
  change A.card ≤ 4 at h1
  change B.card ≤ 4 at h2
  change U.card = 1 + A.card + B.card + X.card at h4
  rw [D.degIn_eq] at hd
  change A.card + B.card = 6 at hd
  have h14 : X.card = 14 := by omega
  have hno : D.NoIndepIn X 4 := hn.nonIn hv
  have h77 := between_self_ge_77 ht hno h14
  rw [D.between_self] at h77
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
      (S.card = 4 → 20 ≤ D.between S X) ∧ (S.card = 3 → 12 ≤ D.between S X) := by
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
  have hsub : D.nbIn (U \ (U.filter fun x => D.degIn U x = 6)) v ⊆
      (A.filter fun x => D.degIn U x ≠ 6) ∪ (B.filter fun x => D.degIn U x ≠ 6) := by
    intro x hx
    obtain ⟨hx',hxv⟩ := mem_nbIn.mp hx
    obtain ⟨hxU,hxL⟩ := Finset.mem_sdiff.mp hx'
    have hne : D.degIn U x ≠ 6 := fun h => hxL (Finset.mem_filter.mpr ⟨hxU,h⟩)
    rcases hxv with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_inIn.mpr ⟨hxU,h⟩,hne⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_outIn.mpr ⟨hxU,h⟩,hne⟩)
  have hhigh := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  change 144 + (D.nbIn (U \ (U.filter fun x => D.degIn U x = 6)) v).card ≤ 2 * D.arcsIn U
  omega

/-- Cota de densidad de un conjunto de 21 vértices sin cinco independientes. -/
theorem density21 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 21) : 74 ≤ D.arcsIn U := by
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
  have hpos : 0 < L.card := by omega
  have localH (x : V) (hx : x ∈ L) : 144 + D.degIn H x ≤ 2 * D.arcsIn U :=
    low21 D ht hn hu (by omega) hmin (hL hx) (eqL x hx)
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
  by_cases h11 : L.card ≤ 11
  · exact bloc D ht hn L hL (by decide : 3+2=5) forces_3_9 forces_2_4 (by omega)
      (by change 4+3*2 ≤ H.card; omega) htwo
  have hzero (x : V) (hx : x ∈ L) : D.degIn H x ≤ 0 := by
    have := localH x hx
    omega
  exact bloc D ht hn L hL (by decide : 3+2=5) forces_3_9 forces_2_4 (by omega)
    (by change 4+3*0 ≤ H.card; omega) hzero

end K63.Puro

#print axioms K63.Puro.density21
