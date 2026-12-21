import Grados31

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

theorem sideCard {U W : Finset V} (wu : W ⊆ U) (v : V) :
    (D.nbIn U v ∩ W).card = D.degIn W v := by
  have eq : D.nbIn U v ∩ W = D.nbIn W v := by
    ext x
    simp only [mem_inter,mem_nbIn]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨wu h.1,h.2⟩,h.1⟩⟩
  rw [eq]; rfl

theorem totalSides {U A B : Finset V} {v : V} (P : Lado D U v A B) :
    D.degIn (bajos D U) v = (A ∩ bajos D U).card + (B ∩ bajos D U).card := by
  have eq : (A ∪ B) ∩ bajos D U = (A ∩ bajos D U) ∪ (B ∩ bajos D U) := by
    ext x; simp [or_and_right]
  rw [← sideCard D (show bajos D U ⊆ U from filter_subset _ _),P.eq,eq]
  exact card_union_of_disjoint
    (disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left P.ab))

theorem separado {U : Finset V} {v : V} {T : Finset V}
    (hi : D.IsIndep T) (hv : v ∈ T) : Disjoint (D.nbIn U v) T := by
  refine disjoint_left.mpr fun x hx xt => ?_
  exact (mem_nbIn.mp hx).2.elim (hi x xt v hv) (hi v hv x xt)

theorem cupla {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (he : D.arcsIn U = 152)
    {v w : V} (hv : v ∈ bajos D U) (hw : w ∈ bajos D U)
    (ne : w ≠ v) (na : ¬ D.Adj w v) :
    let L := bajos D U
    D.degIn L v = 3 ∧ (D.nbIn L v ∪ D.nbIn L w).card = 4 ∧
      D.nbIn U v ∩ D.nbIn U w ⊆ L := by
  let L := bajos D U
  have lu : L ⊆ U := filter_subset _ _
  have six : L.card = 6 := by have := cuenta D ht hn hu; unfold L; omega
  have deg (x : V) (hx : x ∈ L) : 3 ≤ (D.nbIn L x).card := by
    obtain ⟨A,B,P⟩ := lados D ht hn hx
    have := P.cuentaBaja ht hn hu hx
    dsimp only at this
    change 3 ≤ D.degIn (bajos D U) x
    rw [totalSides D P]
    omega
  have lo := deg v hv
  have hi := deg w hw
  have dv := dos D ht hn hu v w hv hw ne na
  have sub : D.nbIn L v ∩ D.nbIn L w ⊆ D.nbIn U v ∩ D.nbIn U w :=
    inter_subset_inter (filter_subset_filter _ lu) (filter_subset_filter _ lu)
  have ss := card_le_card sub
  have cap : (D.nbIn L v ∪ D.nbIn L w).card ≤ 4 := by
    have s : D.nbIn L v ∪ D.nbIn L w ⊆ (L.erase v).erase w := by
      intro x hx
      rcases mem_union.mp hx with g|g
      · obtain ⟨xl,xv⟩ := mem_nbIn.mp g
        exact mem_erase.mpr ⟨fun e => na (e ▸ xv),
          mem_erase.mpr ⟨fun e => D.not_adj_self v (e ▸ xv),xl⟩⟩
      · obtain ⟨xl,xw⟩ := mem_nbIn.mp g
        exact mem_erase.mpr ⟨fun e => D.not_adj_self w (e ▸ xw),
          mem_erase.mpr ⟨fun e => na ((D.adj_comm _ _).mp (e ▸ xw : D.Adj v w)),xl⟩⟩
    have := card_le_card s
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hw⟩),card_erase_of_mem hv,six] at this
    exact this
  have comb := card_union_add_card_inter (D.nbIn L v) (D.nbIn L w)
  have eq := eq_of_subset_of_card_le sub (by omega)
  change (D.nbIn L v).card = 3 ∧ (D.nbIn L v ∪ D.nbIn L w).card = 4 ∧
    D.nbIn U v ∩ D.nbIn U w ⊆ L
  refine ⟨by omega,by omega,?_⟩
  rw [← eq]
  exact inter_subset_left.trans (filter_subset _ _)

/-- Con seis vértices de grado nueve, dos no adyacentes cubren entre ambos
a los otros cuatro. Por lo tanto no puede haber una terna independiente. -/
theorem sinTres {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (he : D.arcsIn U = 152) :
    D.NoIndepIn (bajos D U) 3 := by
  intro T ts tc ti
  let L := bajos D U
  have six : L.card = 6 := by have := cuenta D ht hn hu; unfold L; omega
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  have na : ¬ D.Adj w v := fun q => q.elim (ti w hw v hv) (ti v hv w hw)
  have hh := (cupla D ht hn hu he (ts hv) (ts hw) ne.symm na).2.1
  let S := D.nbIn L v ∪ D.nbIn L w
  have dis : Disjoint S T := disjoint_union_left.mpr ⟨separado D ti hv,separado D ti hw⟩
  have sub : S ∪ T ⊆ L := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ts
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  change S.card = 4 at hh
  omega

/-- El caso de seis grados nueve es imposible. -/
theorem noSeis (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (he : D.arcsIn U = 152) : False := by
  let L := bajos D U
  have lu : L ⊆ U := filter_subset _ _
  have six : L.card = 6 := by have := cuenta D ht hn hu; unfold L; omega
  have no : D.NoIndepIn L 3 := sinTres D ht hn hu he
  have de (x : V) (hx : x ∈ L) : D.degIn L x = 3 := by
    have a := no.card_lt (D.outIn_subset L x) (isIndep_outIn ht L x)
    have b := no.card_lt (D.inIn_subset L x) (isIndep_inIn ht L x)
    have := D.degIn_eq L x
    have := unionDegree D L hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D.nonIn L x).card by omega)
    obtain ⟨yl,ne,na⟩ := mem_nonIn.mp hy
    exact (cupla D ht hn hu he hx yl ne na).1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨A,B,P⟩ := lados D ht hn hv
  have alc : (A ∩ L).card = 1 := by
    have hh := P.cuentaBaja ht hn hu hv
    dsimp only at hh
    have h := totalSides D P
    have := de v hv
    unfold L at *
    omega
  obtain ⟨a,eq⟩ := card_eq_one.mp alc
  have aa : a ∈ A ∩ L := by rw [eq]; exact mem_singleton_self _
  obtain ⟨ha,al⟩ := mem_inter.mp aa
  have av : D.Adj a v := (mem_nbIn.mp (show a ∈ D.nbIn U v by
    rw [P.eq]; exact mem_union_left _ ha)).2
  have hit (x : V) (hx : x ∈ D.nonIn L v) : D.Adj a x := by
    obtain ⟨xl,ne,na⟩ := mem_nonIn.mp hx
    have com := (cupla D ht hn hu he hv xl ne na).2.2
    have meet : ∃ z ∈ A, D.Adj z x := by
      by_contra! none
      have out : x ∉ A := by
        intro h
        have xv : x ∈ D.nbIn U v := by rw [P.eq]; exact mem_union_left _ h
        exact na (mem_nbIn.mp xv).2
      have := hn.card_lt (insert_subset (lu xl) P.au) (isIndep_insert P.ia none)
      rw [card_insert_of_notMem out,P.ca] at this
      omega
    obtain ⟨z,za,zx⟩ := meet
    have zv : z ∈ D.nbIn U v := by rw [P.eq]; exact mem_union_left _ za
    have zl := com (mem_inter.mpr ⟨zv,mem_nbIn.mpr ⟨P.au za,zx⟩⟩)
    have za' : z = a := mem_singleton.mp (eq ▸ (mem_inter.mpr ⟨za,zl⟩ : z ∈ A ∩ L))
    exact za' ▸ zx
  have sub : D.nonIn L a ⊆ B := by
    intro x h
    obtain ⟨xl,ne,na⟩ := mem_nonIn.mp h
    have xv : D.Adj x v := by
      by_contra n
      have dist : x ≠ v := fun e => na ((D.adj_comm _ _).mp (e ▸ av : D.Adj a x))
      exact na ((D.adj_comm _ _).mp (hit x (mem_nonIn.mpr ⟨xl,dist,n⟩)))
    have xb : x ∈ A ∪ B := by rw [← P.eq]; exact mem_nbIn.mpr ⟨lu xl,xv⟩
    refine (mem_union.mp xb).resolve_left fun xa => ne ?_
    have hxa : x ∈ A ∩ L := mem_inter.mpr ⟨xa,xl⟩
    rwa [eq,mem_singleton] at hxa
  have small := (no.nonIn al).card_lt (Subset.refl _) (P.ib.mono sub)
  have := de a al
  have := unionDegree D L al
  omega

theorem e31 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) : 153 ≤ D.arcsIn U := by
  have := Rigidez.e31 D U ht hn hu
  by_contra! h
  exact noSeis D U ht hn hu (by omega)

end K63.Puro.Red31

#print axioms K63.Puro.Red31.e31
