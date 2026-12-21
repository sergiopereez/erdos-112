import Blancos31

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

/-- Las tres secuencias de grados todavía posibles en orden 31. -/
theorem secuencias31 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) :
    (∀ v ∈ U, D.degIn U v = 9 ∨ D.degIn U v = 10) ∧
    ((D.arcsIn U = 153 ∧ (bajos D U).card = 4) ∨
     (D.arcsIn U = 154 ∧ (bajos D U).card = 2) ∨
     (D.arcsIn U = 155 ∧ (bajos D U).card = 0)) := by
  constructor
  · intro v hv
    have := grados D ht hn hu v hv
    omega
  · have := cuenta D ht hn hu
    have := e31 D U ht hn hu
    omega

/-- El máximo 70 en el núcleo de un vértice alto se reduce en función
del número de vértices de grado nueve que permanecen allí. -/
theorem alto {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) {v : V} (hv : v ∈ U) (hd : D.degIn U v = 10) :
    let X := D.nonIn U v
    X.card = 20 ∧ 67 ≤ D.arcsIn X ∧
    2*D.arcsIn X + (X ∩ bajos D U).card ≤ 140 ∧
    (D.arcsIn X = 70 →
      D.between (D.outIn U v) X = 30 ∧ D.between (D.inIn U v) X = 30) := by
  obtain ⟨a,b,c,h⟩ := local_bounds ht hn forces_5_23 hv
  have hh := D.degIn_eq U v
  have hx : (D.nonIn U v).card = 20 := by omega
  have den := extra20 D _ ht (hn.nonIn hv) hx
  have ca := lemma2_out ht hn (U:=U) (v:=v) (by omega)
  have cb := lemma2_in ht hn (U:=U) (v:=v) (by omega)
  have hs := suma D ht hn hu _ (D.nonIn_subset U v)
  rw [D.sum_degIn_nonIn,D.between_self] at hs
  exact ⟨hx,den,by omega,by omega⟩

/-- Si hay algún grado nueve, al menos 18 vértices de grado diez tienen
núcleos de a lo sumo 69 arcos. -/
theorem muchos69 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (hl : (bajos D U).Nonempty) :
    18 ≤ (U.filter fun x => D.degIn U x = 10 ∧ D.arcsIn (D.nonIn U x) ≤ 69).card := by
  obtain ⟨v,hv⟩ := hl
  have vu : v ∈ U := (mem_filter.mp hv).1
  have dv : D.degIn U v = 9 := (mem_filter.mp hv).2
  have h : (D.nonIn U v).card = 21 := by have := unionDegree D U vu; omega
  have ne : v ∉ D.nonIn U v := fun q => (mem_nonIn.mp q).2.1 rfl
  have sub : D.nonIn U v \ (bajos D U).erase v ⊆
      U.filter fun x => D.degIn U x = 10 ∧ D.arcsIn (D.nonIn U x) ≤ 69 := by
    intro x hx
    obtain ⟨xx,nl⟩ := mem_sdiff.mp hx
    obtain ⟨xu,xv,na⟩ := mem_nonIn.mp xx
    have dx : D.degIn U x = 10 := by
      have := grados D ht hn hu x xu
      by_contra bad
      exact nl (mem_erase.mpr ⟨xv,mem_filter.mpr ⟨xu,by omega⟩⟩)
    have vx : v ∈ D.nonIn U x := mem_nonIn.mpr ⟨vu,xv.symm,fun q => na ((D.adj_comm _ _).mp q)⟩
    have n := card_pos.mpr ⟨v,mem_inter.mpr ⟨vx,hv⟩⟩
    have t := (alto D ht hn hu xu dx).2.2.1
    exact mem_filter.mpr ⟨xu,dx,by omega⟩
  have small := (secuencias31 D U ht hn hu).2
  have high := (le_card_sdiff ((bajos D U).erase v) (D.nonIn U v)).trans (card_le_card sub)
  rw [card_erase_of_mem hv,h] at high
  omega

/-- Si hay cuatro grados nueve, cada uno tiene otro grado nueve en su
lado de cuatro. A lo sumo 32 contactos van hacia los 27 grados diez. -/
theorem muchos68 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (hl : (bajos D U).card = 4) :
    11 ≤ (U.filter fun x => D.degIn U x = 10 ∧ D.arcsIn (D.nonIn U x) ≤ 68).card := by
  let L := bajos D U
  let H := U \ L
  let R := H.filter fun v => D.degIn L v ≤ 1
  have lu : L ⊆ U := filter_subset _ _
  have ru : R ⊆ H := filter_subset _ _
  have cl : L.card = 4 := hl
  have ch : H.card = 27 := by have := card_sdiff_add_card_eq_card lu; unfold H; omega
  have he : D.arcsIn U = 153 := by have := cuenta D ht hn hu; omega
  have split (x : V) : D.degIn H x + D.degIn L x = D.degIn U x := by
    simp only [H,degIn,nbIn,card_filter]
    exact sum_sdiff lu
  have low (v : V) (hv : v ∈ L) : D.degIn H v ≤ 8 := by
    obtain ⟨_,_,P⟩ := lados D ht hn hv
    have eq := P.cuentaBaja ht hn hu hv
    dsimp only at eq
    have dv : D.degIn U v = 9 := (mem_filter.mp hv).2
    have := totalSides D P
    have ee := split v
    unfold L at ee
    omega
  have cap : D.between H L ≤ L.card • 8 := sum_le_card_nsmul L (D.degIn H) 8 low
  rw [symm,smul_eq_mul,cl] at cap
  have lb (x : V) (hx : x ∈ H) : 2 ≤ D.degIn L x + (if D.degIn L x ≤ 1 then 2 else 0) := by
    split_ifs <;> omega
  have sum := sum_le_sum lb
  have aux : (∑ x ∈ H, if D.degIn L x ≤ 1 then 2 else 0) = R.card * 2 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
  rw [sum_add_distrib,aux,sum_const,smul_eq_mul,ch] at sum
  change 27*2 ≤ D.between L H + R.card*2 at sum
  have sub : R ⊆ U.filter fun x => D.degIn U x = 10 ∧ D.arcsIn (D.nonIn U x) ≤ 68 := by
    intro x hx
    obtain ⟨xu,nl⟩ := mem_sdiff.mp (ru hx)
    have dx : D.degIn U x = 10 := by
      have := grados D ht hn hu x xu
      by_contra bad
      exact nl (mem_filter.mpr ⟨xu,by omega⟩)
    have eq : D.nonIn U x ∩ L = L \ D.nbIn L x := by
      ext w
      simp only [mem_sdiff,mem_nonIn,mem_inter,mem_nbIn]
      constructor
      · exact fun g => ⟨g.2,fun j => g.1.2.2 j.2⟩
      · rintro ⟨wl,n⟩
        exact ⟨⟨lu wl,fun h => nl (h ▸ wl),fun a => n ⟨wl,a⟩⟩,wl⟩
    have c := card_sdiff_add_card_eq_card (show D.nbIn L x ⊆ L from filter_subset _ _)
    have dd : (D.nbIn L x).card ≤ 1 := (mem_filter.mp hx).2
    have high := (alto D ht hn hu xu dx).2.2.1
    rw [← c] at cl
    change 2*D.arcsIn (D.nonIn U x) + (D.nonIn U x ∩ L).card ≤ 140 at high
    rw [eq] at high
    exact mem_filter.mpr ⟨xu,dx,by omega⟩
  exact le_trans (show 11 ≤ R.card by omega) (card_le_card sub)

end K63.Puro.Red31

#print axioms K63.Puro.Red31.secuencias31
#print axioms K63.Puro.Red31.muchos69
#print axioms K63.Puro.Red31.muchos68
