import Rigidez

/-! Rigidez adicional de los núcleos de orden 21 con 77 arcos. -/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

theorem splitNb {U : Finset V} (v : V) (f : V → ℕ) :
    (∑ y ∈ D.nbIn U v, f y) =
      (∑ y ∈ D.outIn U v, f y) + (∑ y ∈ D.inIn U v, f y) := by
  simp only [nbIn,outIn,inIn,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have := D.asymm y v
  unfold Adj
  split_ifs <;> first | omega | tauto

theorem unionDegree (U : Finset V) {v : V} (hv : v ∈ U) :
    1 + D.degIn U v + (D.nonIn U v).card = U.card := by
  rw [D.degIn_eq, D.card_eq_of_mem hv, ← Nat.add_assoc]

/-- Los vecinos comunes se cuentan en el grado que desaparece al
restringir al núcleo. -/
theorem shared (U : Finset V) {v w : V} (nw : ¬ D.Adj w v) :
    (D.nbIn U v ∩ D.nbIn U w).card + D.degIn (D.nonIn U v) w = D.degIn U w := by
  have sub : D.nbIn (D.nonIn U v) w ⊆ D.nbIn U w := filter_subset_filter _ (D.nonIn_subset U v)
  have he : D.nbIn U w \ D.nbIn (D.nonIn U v) w = D.nbIn U v ∩ D.nbIn U w := by
    ext x
    simp only [mem_sdiff,mem_nbIn,mem_nonIn,mem_inter]
    by_cases h : x = v
    · subst x
      simp [show ¬ D.Adj v w from fun a => nw ((D.adj_comm v w).mp a)]
    · by_cases na : D.Adj x v <;> simp [h,na]
  have := card_sdiff_add_card_eq_card sub
  rw [he] at this
  exact this

private theorem eq14 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 14) (v : V) (hv : v ∈ U) : D.degIn U v = 6 := by
  have he := mejora14 D U ht hn hu
  have h (x : V) (hx : x ∈ U) : D.degIn U x ≤ 6 := (degIn_five_or_six ht hn hu hx).2.1
  by_contra hne
  have hi := sum_lt_sum h ⟨v,hv,lt_of_le_of_ne (h v hv) hne⟩
  change D.between U U < ∑ _ ∈ U, (6:ℕ) at hi
  rw [D.between_self,sum_const,smul_eq_mul,hu] at hi
  omega

/-- En un núcleo de orden 21 y 77 arcos todos los grados son 7 u 8. -/
theorem grado77 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 5)
    (hu : U.card = 21) (he : D.arcsIn U = 77) (v : V) (hv : v ∈ U) :
    7 ≤ D.degIn U v := by
  let L := U.filter fun x => D.degIn U x = 6
  have lu : L ⊆ U := filter_subset _ _
  have low (x : V) (h : x ∈ L) : D.degIn U x = 6 := (mem_filter.mp h).2
  have deg (x : V) (h : x ∈ U) : 6 ≤ D.degIn U x ∧ D.degIn U x ≤ 8 := by
    obtain ⟨a,b,c,d⟩ := local_bounds ht hn forces_4_15 h
    rw [D.degIn_eq]
    omega
  have size (x : V) (h : x ∈ L) : (D.nonIn U x).card = 14 := by
    have := unionDegree D U (lu h)
    rw [low x h] at this
    omega
  have comm (x : V) (h : x ∈ L) (y : V) (hy : y ∈ U) (ne : y ≠ x)
      (na : ¬ D.Adj y x) : (D.nbIn U x ∩ D.nbIn U y).card + 6 = D.degIn U y := by
    have c := shared D U na
    rwa [eq14 D ht (hn.nonIn (lu h)) (size x h) y (mem_nonIn.mpr ⟨hy,ne,na⟩)] at c
  have together (y : V) (hy : y ∈ U) (a : V) (ha : a ∈ D.nbIn L y)
      (b : V) (hb : b ∈ D.nbIn L y) (ne : b ≠ a) : D.Adj b a := by
    obtain ⟨al,ay⟩ := mem_nbIn.mp ha
    obtain ⟨bl,by'⟩ := mem_nbIn.mp hb
    by_contra bad
    have c := comm a al b (lu bl) ne bad
    rw [low b bl] at c
    have ycom : y ∈ D.nbIn U a ∩ D.nbIn U b := mem_inter.mpr
      ⟨mem_nbIn.mpr ⟨hy,(D.adj_comm _ _).mp ay⟩,mem_nbIn.mpr ⟨hy,(D.adj_comm _ _).mp by'⟩⟩
    have := card_pos.mpr ⟨y,ycom⟩
    omega
  have two (y : V) (hy : y ∈ U) : D.degIn L y ≤ 2 := by
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ :=
      two_lt_card_iff.mp (show 2 < (D.nbIn L y).card from h)
    exact ht (D.hasTT_of_four (mem_nbIn.mp ha).2 (together y hy b hb a ha ab)
      (together y hy c hc a ha ac) ((D.adj_comm _ _).mp (mem_nbIn.mp hb).2)
      ((D.adj_comm _ _).mp (mem_nbIn.mp hc).2) (together y hy c hc b hb bc))
  have around (x : V) (hx : x ∈ L) :
      D.degIn L x = 2 ∧ ∀ y ∈ D.nbIn U x, D.degIn U y ≤ 7 := by
    have h := Direct.any_vertex D ht hn (lu hx)
    dsimp only at h
    rw [he, size x hx, low x hx, ← splitNb] at h
    have de := mejora14 D _ ht (hn.nonIn (lu hx)) (size x hx)
    let f (y : V) := D.degIn U y + if y ∈ L then 1 else 0
    have lower (y : V) (hy : y ∈ D.nbIn U x) : 7 ≤ f y := by
      have yu := (mem_nbIn.mp hy).1
      have := deg y yu
      unfold f
      simp only [L,mem_filter,yu,true_and]
      split_ifs <;> omega
    have count : (D.nbIn U x).filter (fun y => y ∈ L) = D.nbIn L x := by
      ext w
      simp only [mem_filter,mem_nbIn]
      exact ⟨fun g => ⟨g.2,g.1.2⟩,fun g => ⟨⟨lu g.1,g.2⟩,g.1⟩⟩
    have sl := sum_le_sum lower
    have eq : (∑ _y ∈ D.nbIn U x, (7:ℕ)) = 42 := by
      rw [sum_const,smul_eq_mul,show (D.nbIn U x).card = 6 from low x hx]
    have sf : (∑ y ∈ D.nbIn U x, f y) = (∑ y ∈ D.nbIn U x, D.degIn U y) + D.degIn L x := by
      unfold f
      rw [sum_add_distrib, ← card_filter, count]
      rfl
    have := two x (lu hx)
    refine ⟨by omega,?_⟩
    intro y hy
    have yy := (sum_eq_sum_iff_of_le lower).mp (by omega) y hy
    unfold f at yy
    omega
  have bound (y : V) (hy : y ∈ U) : D.degIn U y + D.degIn L y ≤ 8 := by
    have dy := deg y hy
    have ty := two y hy
    by_cases h : D.degIn U y = 6
    · omega
    by_cases h0 : D.degIn L y = 0
    · omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (D.nbIn L y).card from Nat.pos_of_ne_zero h0)
    obtain ⟨al,ay⟩ := mem_nbIn.mp ha
    have ya : y ∈ D.nbIn U a := mem_nbIn.mpr ⟨hy,(D.adj_comm _ _).mp ay⟩
    obtain ⟨da,cap⟩ := around a al
    have d7 := cap y ya
    by_contra! bad
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (D.nbIn L a \ (D.nbIn L y).erase a).card by
      have := le_card_sdiff ((D.nbIn L y).erase a) (D.nbIn L a)
      rw [card_erase_of_mem ha] at this
      unfold degIn at da ty
      omega)
    obtain ⟨ca,out⟩ := mem_sdiff.mp hc
    obtain ⟨cl,cad⟩ := mem_nbIn.mp ca
    have cy : ¬ D.Adj c y := fun adj =>
      out (mem_erase.mpr ⟨fun eq => D.not_adj_self a (eq ▸ cad),mem_nbIn.mpr ⟨cl,adj⟩⟩)
    have ne : y ≠ c := fun eq => h (eq ▸ low c cl)
    have sub : D.nbIn L y ⊆ D.nbIn U c ∩ D.nbIn U y := by
      intro b bh
      obtain ⟨bl,by'⟩ := mem_nbIn.mp bh
      refine mem_inter.mpr ⟨mem_nbIn.mpr ⟨lu bl,?_⟩,mem_nbIn.mpr ⟨lu bl,by'⟩⟩
      by_cases ba : b = a
      · subst b; exact (D.adj_comm _ _).mp cad
      have bna := together y hy a ha b bh ba
      exact together a (lu al) c ca b (mem_nbIn.mpr ⟨bl,bna⟩)
        (fun eq => cy (eq ▸ by'))
    have := card_le_card sub
    have c1 := comm c cl y hy ne (fun q => cy ((D.adj_comm _ _).mp q))
    unfold degIn at bad
    change (D.nbIn U y).card ≤ 7 at d7
    unfold degIn at c1
    omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,hu] at total
  change D.between U U + D.between L U ≤ _ at total
  rw [D.between_self,he,symm D L U] at total
  unfold between at total
  rw [sum_congr rfl low,sum_const,smul_eq_mul] at total
  by_contra! bad
  have dy := deg v hv
  have vl : v ∈ L := mem_filter.mpr ⟨hv,by omega⟩
  have dv := (around v vl).1
  have := unionDegree D L vl
  omega

end K63.Puro.Red31

#print axioms K63.Puro.Red31.grado77
