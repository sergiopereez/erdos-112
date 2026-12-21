/-
  Densidades de los núcleos de órdenes 14 y 22.
  La regularidad en orden ocho permite reforzar la cuenta de los
  vértices de grado cinco sin clasificar ningún grafo.
-/
import Cortes

namespace K63.Puro
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

private theorem pair_in {L : Finset V} (ht : ¬ D.HasTT) (hl : 4 ≤ L.card) :
    ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ ¬ D.Adj u v := by
  obtain ⟨P,hP,h2,hi⟩ := (forces_2_4.exists_of_card_le D hl).resolve_left ht
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < P.card by omega)
  exact ⟨u,hP hu,v,hP hv,hn,fun h => h.elim (hi u hu v hv) (hi v hv u hu)⟩

/-- Entre los vértices de grado cinco, cada uno deja a lo sumo un no vecino.
Si u y v son dos de ellos no adyacentes, cuatro de los cinco vecinos de v
están entre los no vecinos de u y ninguno de esos cuatro tiene grado cinco. -/
theorem density14 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 14) : 41 ≤ D.arcsIn U := by
  let L := U.filter fun w => D.degIn U w = 5
  have sum : (∑ w ∈ U, (D.degIn U w + if D.degIn U w = 5 then 1 else 0)) =
      ∑ _w ∈ U, 6 := by
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨a,b,_⟩ := degIn_five_or_six ht hn hu hw
    split_ifs <;> omega
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hu] at sum
  change D.between U U + L.card = 14*6 at sum
  rw [D.between_self] at sum
  by_contra! h
  obtain ⟨u,huL,v,hvL,huv,hnuv⟩ := pair_in D (L:=L) ht (by omega)
  obtain ⟨huU,hu5⟩ := mem_filter.mp huL
  obtain ⟨hvU,hv5⟩ := mem_filter.mp hvL
  let X := D.nonIn U u
  have hvX : v ∈ X := mem_nonIn.mpr ⟨hvU,Ne.symm huv,fun h => hnuv ((D.adj_comm v u).mp h)⟩
  have huY : u ∈ D.nonIn U v := mem_nonIn.mpr ⟨huU,huv,hnuv⟩
  have hx : X.card = 8 := by
    obtain ⟨_,_,_,_,hc⟩ := degIn_five_or_six ht hn hu huU
    change D.degIn U u + X.card = 13 at hc
    omega
  have hv4 : (D.nbIn X v).card = 4 := degIn_eq_four ht (hn.nonIn huU) hx hvX
  have lowU := card_five_nonIn_le_one ht hn hu huU hu5
  have lowV := card_five_nonIn_le_one ht hn hu hvU hv5
  have sub : D.nbIn X v ⊆ D.nbIn U v := filter_subset_filter _ (D.nonIn_subset U u)
  have diff : (D.nbIn U v \ D.nbIn X v).card + (D.nbIn X v).card =
      (D.nbIn U v).card := card_sdiff_add_card_eq_card sub
  have few : L ⊆ insert v (insert u (D.nbIn U v \ D.nbIn X v)) := by
    intro w hw
    obtain ⟨hwU,hw5⟩ := mem_filter.mp hw
    by_cases hwv : w = v
    · exact mem_insert.mpr (Or.inl hwv)
    apply mem_insert_of_mem
    by_cases hwu : w = u
    · exact mem_insert.mpr (Or.inl hwu)
    apply mem_insert_of_mem
    have adj : D.Adj w v := by
      by_contra bad
      have hwY : w ∈ D.nonIn U v := mem_nonIn.mpr ⟨hwU,hwv,bad⟩
      exact hwu (card_le_one_iff.mp lowV (mem_filter.mpr ⟨hwY,hw5⟩)
        (mem_filter.mpr ⟨huY,hu5⟩))
    apply mem_sdiff.mpr
    refine ⟨mem_nbIn.mpr ⟨hwU,adj⟩, ?_⟩
    intro hwX
    exact hwv (card_le_one_iff.mp lowU (mem_filter.mpr ⟨(mem_nbIn.mp hwX).1,hw5⟩)
      (mem_filter.mpr ⟨hvX,hv5⟩))
  have hc := card_le_card few
  have hc1 := card_insert_le v (insert u (D.nbIn U v \ D.nbIn X v))
  have hc2 := card_insert_le u (D.nbIn U v \ D.nbIn X v)
  unfold degIn at hv5
  omega

/-- Para cada vértice de grado siete, contar el corte del lado de cuatro
da una cota inferior de sus vecinos de grado siete en el lado opuesto. -/
private theorem low22 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 22) {v : V} (hv : v ∈ U) (hv7 : D.degIn U v = 7) :
    89 ≤ D.arcsIn U + D.degIn (U.filter fun w => D.degIn U w = 7) v ∧
    86 ≤ D.arcsIn U := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  let L := U.filter fun w => D.degIn U w = 7
  obtain ⟨ha,hb,_,hc⟩ := local_bounds ht hn forces_4_15 hv
  change A.card ≤ 4 at ha
  change B.card ≤ 4 at hb
  change U.card = 1 + A.card + B.card + X.card at hc
  rw [D.degIn_eq] at hv7
  change A.card + B.card = 7 at hv7
  have hx : X.card = 14 := by omega
  have h41 := density14 D X ht (hn.nonIn hv) hx
  have aux (S T : Finset V) (ss : S ⊆ U) (ts : T ⊆ D.nbIn U v)
      (hi : D.IsIndep S) (hd : Disjoint S X) (s4 : S.card = 4) (t3 : T.card = 3)
      (eq : D.arcsIn U = D.arcsIn X + S.card + D.between S X +
        (∑ w ∈ T, D.degIn U w)) :
      89 ≤ D.arcsIn U + D.degIn L v ∧ 86 ≤ D.arcsIn U := by
    have cut := lemma2 ht hi hd (by
      rw [s4]
      exact hn.mono (union_subset ss (D.nonIn_subset U v)))
    have cap (w : V) (hw : w ∈ T) : 8 ≤ D.degIn U w + if D.degIn U w = 7 then 1 else 0 := by
      obtain ⟨_,_,h1,h2⟩ := local_bounds ht hn forces_4_15 (mem_nbIn.mp (ts hw)).1
      have h3 := D.degIn_eq U w
      split_ifs <;> omega
    have sum := card_nsmul_le_sum T (fun w => D.degIn U w +
      if D.degIn U w = 7 then 1 else 0) 8 cap
    rw [sum_add_distrib,← card_filter,smul_eq_mul] at sum
    have sub : (T.filter fun w => D.degIn U w = 7) ⊆ D.nbIn L v := by
      intro w hw
      obtain ⟨hwT,hw7⟩ := mem_filter.mp hw
      obtain ⟨hwU,hwv⟩ := mem_nbIn.mp (ts hwT)
      exact mem_nbIn.mpr ⟨mem_filter.mpr ⟨hwU,hw7⟩,hwv⟩
    have b1 := card_le_card sub
    have b2 := card_le_card (filter_subset (fun w => D.degIn U w = 7) T)
    unfold degIn
    constructor <;> omega
  obtain ⟨ea,eb⟩ := cost D hv ht
  by_cases a4 : A.card = 4
  · exact aux A B (D.outIn_subset U v)
      (fun _ hw => mem_nbIn.mpr ⟨(mem_inIn.mp hw).1,Or.inl (mem_inIn.mp hw).2⟩)
      (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v) a4 (by omega) ea
  · exact aux B A (D.inIn_subset U v)
      (fun _ hw => mem_nbIn.mpr ⟨(mem_outIn.mp hw).1,Or.inr (mem_outIn.mp hw).2⟩)
      (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v) (by omega) (by omega) eb

/-- Los 22 vértices tienen grado ocho. De otro modo, con 87 arcos habría
dos vértices de grado siete y cada uno necesitaría dos vecinos de ese grado.
Con 86 habría cuatro, todos adyacentes entre sí. -/
theorem density22 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 22) : 88 ≤ D.arcsIn U := by
  let L := U.filter fun w => D.degIn U w = 7
  have sum : (∑ w ∈ U, (D.degIn U w + if D.degIn U w = 7 then 1 else 0)) =
      ∑ _w ∈ U, 8 := by
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨a,b,c,d⟩ := local_bounds ht hn forces_4_15 hw
    have := D.degIn_eq U w
    split_ifs <;> omega
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,hu] at sum
  change D.between U U + L.card = 22*8 at sum
  rw [D.between_self] at sum
  by_contra! h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  have b (w : V) (hw : w ∈ L) :
      89 ≤ D.arcsIn U + (D.nbIn L w).card ∧ 86 ≤ D.arcsIn U :=
    low22 D ht hn hu (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have sub (w : V) : D.nbIn L w ⊆ L.erase w := by
    intro x hx
    obtain ⟨xl,xw⟩ := mem_nbIn.mp hx
    exact mem_erase.mpr ⟨fun h => D.not_adj_self w (h ▸ xw),xl⟩
  have bound := card_le_card (sub v)
  rw [card_erase_of_mem hv] at bound
  obtain ⟨b1,b2⟩ := b v hv
  obtain ⟨u,huL,w,hwL,huw,hna⟩ := pair_in D (L:=L) ht (by omega)
  obtain ⟨b3,_⟩ := b w hwL
  have small : D.nbIn L w ⊆ (L.erase w).erase u := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hna (h ▸ (mem_nbIn.mp hx).2),sub w hx⟩
  have hw := card_le_card small
  rw [card_erase_of_mem (mem_erase.mpr ⟨huw,huL⟩),card_erase_of_mem hwL] at hw
  omega

end K63.Puro

#print axioms K63.Puro.density14
#print axioms K63.Puro.density22
