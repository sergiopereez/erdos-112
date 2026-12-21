import Mejora20

/-!
En un conjunto de catorce vértices sin cuatro independientes, la ausencia
de triángulos transitivos obliga a tener seis vecinos en cada vértice.
-/
namespace K63.Puro
open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

namespace Fourteen

private theorem exceptOne {U : Finset V} (hu : U.card = 14)
    (f : V → ℕ) (fs : ∑ x ∈ U, f x = 41) (cap : ∀ x ∈ U, f x ≤ 3) :
    ∃ p ∈ U, f p = 2 ∧ ∀ x ∈ U, x ≠ p → f x = 3 := by
  obtain ⟨p,hp,h2⟩ : ∃ p ∈ U, f p ≠ 3 := by
    by_contra! h
    rw [sum_congr rfl h,sum_const,smul_eq_mul,hu] at fs
    omega
  have r := Finset.sum_le_card_nsmul (U.erase p) (fun y => f y) 3
    (fun x hx => cap x (mem_of_mem_erase hx))
  rw [smul_eq_mul,card_erase_of_mem hp,hu] at r
  rw [← Finset.add_sum_erase U f hp] at fs
  have h3 := cap p hp
  refine ⟨p,hp,by omega,?_⟩
  intro x hx hne
  have hx' := mem_erase.mpr ⟨hne,hx⟩
  have r2 := Finset.sum_le_card_nsmul ((U.erase p).erase x) (fun y => f y) 3
    (fun w hw => cap w (mem_of_mem_erase (mem_of_mem_erase hw)))
  rw [smul_eq_mul,card_erase_of_mem hx',card_erase_of_mem hp,hu] at r2
  rw [← Finset.add_sum_erase (U.erase p) f hx'] at fs
  have := cap x hx
  omega

private theorem cover {S I : Finset V} (hi : D.IsIndep S) (hd : Disjoint S I)
    (hn : D.NoIndepIn (S ∪ I) (S.card+1)) {x : V} (hx : x ∈ I) :
    ∃ a ∈ S, D.Adj a x := by
  by_contra! h
  have hnx := Finset.disjoint_right.mp hd hx
  apply hn (insert x S) (insert_subset (mem_union_right _ hx) subset_union_left)
    (card_insert_of_notMem hnx)
  exact isIndep_insert hi h

private theorem pair {S I : Finset V} (hi : D.IsIndep S) (hd : Disjoint S I)
    (hn : D.NoIndepIn (S ∪ I) (S.card+1)) {x y a : V} (ha : a ∈ S) (hx : x ∈ I)
    (hy : y ∈ I) (hne : x ≠ y)
    (px : ∀ v ∈ S, D.Adj v x → v = a)
    (py : ∀ v ∈ S, D.Adj v y → v = a) : D.Adj x y := by
  by_contra h
  have hxS := Finset.disjoint_right.mp hd hx
  have hyS := Finset.disjoint_right.mp hd hy
  have hy' : y ∉ S.erase a := fun h => hyS (mem_of_mem_erase h)
  have hx' : x ∉ insert y (S.erase a) := by
    intro hm
    exact (mem_insert.mp hm).elim hne (fun h => hxS (mem_of_mem_erase h))
  have hs : 0 < S.card := card_pos.mpr ⟨a,ha⟩
  apply hn (insert x (insert y (S.erase a))) (insert_subset (mem_union_right _ hx)
    (insert_subset (mem_union_right _ hy) ((erase_subset _ _).trans subset_union_left)))
  · rw [card_insert_of_notMem hx',card_insert_of_notMem hy',card_erase_of_mem ha]
    omega
  · have hh := isIndep_insert (y:=y) (hi.mono (erase_subset a S))
      (fun v hv h => (mem_erase.mp hv).1 (py v (mem_of_mem_erase hv) h))
    refine isIndep_insert hh fun v hv h' => ?_
    rcases mem_insert.mp hv with rfl | hv'
    · exact h ((D.adj_comm _ _).mp h')
    · exact (mem_erase.mp hv').1 (px v (mem_of_mem_erase hv') h')

/-- Dentro de los ocho no vecinos cada vértice tiene dos contactos en
cada dirección. Solo queda libre un lugar por dirección hacia el exterior. -/
private theorem outside {U X : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (xs : X ⊆ U) (hnX : D.NoIndepIn X 3) (h8 : X.card = 8) {x : V} (hx : x ∈ X) :
    (∀ y ∈ U, y ∉ X → ∀ z ∈ U, z ∉ X → D.arc x y → D.arc x z → y = z) ∧
    (∀ y ∈ U, y ∉ X → ∀ z ∈ U, z ∉ X → D.arc y x → D.arc z x → y = z) := by
  obtain ⟨o,i,_,_⟩ := local_bounds ht hnX forces_2_4 hx
  have hd := degIn_eq_four ht hnX h8 hx
  rw [D.degIn_eq] at hd
  obtain ⟨o',i',_,_⟩ := local_bounds ht hn forces_3_9 (xs hx)
  have h1 := card_sdiff_add_card_eq_card (show D.outIn X x ⊆ D.outIn U x from
      filter_subset_filter _ xs)
  have h2 := card_sdiff_add_card_eq_card (show D.inIn X x ⊆ D.inIn U x from
      filter_subset_filter _ xs)
  constructor
  · have m : (D.outIn U x \ D.outIn X x).card ≤ 1 := by omega
    exact fun y hy ny z hz nz a b => card_le_one_iff.mp m
      (mem_sdiff.mpr ⟨mem_outIn.mpr ⟨hy,a⟩,fun h => ny (mem_outIn.mp h).1⟩)
      (mem_sdiff.mpr ⟨mem_outIn.mpr ⟨hz,b⟩,fun h => nz (mem_outIn.mp h).1⟩)
  · have m : (D.inIn U x \ D.inIn X x).card ≤ 1 := by omega
    exact fun y hy ny z hz nz a b => card_le_one_iff.mp m
      (mem_sdiff.mpr ⟨mem_inIn.mpr ⟨hy,a⟩,fun h => ny (mem_inIn.mp h).1⟩)
      (mem_sdiff.mpr ⟨mem_inIn.mpr ⟨hz,b⟩,fun h => nz (mem_inIn.mp h).1⟩)

private theorem omitOne {S : Finset V} (ht : ¬ D.HasTT) (hs : S.card = 3)
    (cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.Adj x y) (a : V) :
    ∃ x ∈ S, ¬ D.Adj a x := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp (show 2 < S.card by omega)
  exact ht (D.hasTT_of_four (h x hx) (h y hy) (h z hz)
    (cl x hx y hy hxy) (cl x hx z hz hxz) (cl y hy z hz hyz))

/-- Una pareja no adyacente puede extenderse en un conjunto sin cuatro
independientes solo por vértices mutuamente adyacentes. -/
private theorem avoidPair {U B X : Finset V} (hn : D.NoIndepIn U 4)
    (bu : B ⊆ U) (xu : X ⊆ U) (bi : D.IsIndep B) (hd : Disjoint B X)
    (hb : B.card = 2) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (ax : ∀ z ∈ B, ¬ D.Adj z x) (ay : ∀ z ∈ B, ¬ D.Adj z y) : D.Adj x y := by
  by_contra h
  have h1 := isIndep_insert bi ax
  have h2 := isIndep_insert (y:=y) h1 (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h
    · exact ay z hz)
  have hny : y ∉ insert x B := fun h =>
    (mem_insert.mp h).elim hne.symm (disjoint_right.mp hd hy)
  have hh := hn.card_lt (insert_subset (xu hy) (insert_subset (xu hx) bu)) h2
  rw [card_insert_of_notMem hny,card_insert_of_notMem (disjoint_right.mp hd hx),hb] at hh
  omega

/-- Descomposición en tres sucesores, dos predecesores y ocho no vecinos. -/
private structure Pivot (U A B X : Finset V) (p : V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn U 4
  hu : U.card = 14
  he : D.arcsIn U = 41
  hp : p ∈ U
  a : A = D.outIn U p
  eqB : B = D.inIn U p
  x : X = D.nonIn U p
  ca : A.card = 3
  cb : B.card = 2
  cx : X.card = 8

namespace Pivot
variable {D} {U A B X : Finset V} {p : V} (P : Pivot D U A B X p)
include P

private theorem au : A ⊆ U := by rw [P.a]; exact D.outIn_subset _ _
private theorem bu : B ⊆ U := by rw [P.eqB]; exact D.inIn_subset _ _
private theorem xu : X ⊆ U := by rw [P.x]; exact D.nonIn_subset _ _
private theorem ai : D.IsIndep A := by rw [P.a]; exact isIndep_outIn P.ht _ _
private theorem bi : D.IsIndep B := by rw [P.eqB]; exact isIndep_inIn P.ht _ _
private theorem ax : Disjoint A X := by rw [P.a,P.x]; exact D.disjoint_outIn_nonIn _ _
private theorem bx : Disjoint B X := by rw [P.eqB,P.x]; exact D.disjoint_inIn_nonIn _ _
private theorem ab : Disjoint A B := by
  rw [P.a,P.eqB]
  exact disjoint_left.mpr fun y hy hy' => D.asymm _ _ (mem_outIn.mp hy).2 (mem_inIn.mp hy').2
private theorem noX : D.NoIndepIn X 3 := by rw [P.x]; exact P.hn.nonIn P.hp
private theorem noAX : D.NoIndepIn (A ∪ X) (A.card+1) := by
  rw [P.ca]
  exact P.hn.mono (union_subset P.au P.xu)
private theorem coverA {x : V} (hx : x ∈ X) :
    ∃ a ∈ A, D.Adj a x := cover D P.ai P.ax P.noAX hx

private theorem outsideX {x : V} (hx : x ∈ X) :
    (∀ y ∈ U, y ∉ X → ∀ z ∈ U, z ∉ X → D.arc x y → D.arc x z → y = z) ∧
    (∀ y ∈ U, y ∉ X → ∀ z ∈ U, z ∉ X → D.arc y x → D.arc z x → y = z) :=
  outside D P.ht P.hn P.xu P.noX P.cx hx

private theorem priv {x b : V} (hx : x ∈ X) (hb : b ∈ B) (hbx : D.Adj b x) :
    (∀ a ∈ A, ∀ c ∈ A, D.Adj a x → D.Adj c x → a = c) ∧
    (∀ a ∈ A, D.Adj a x → (D.arc b x → D.arc x a) ∧ (D.arc x b → D.arc a x)) := by
  have out := P.outsideX hx
  have dirs (a : V) (ha : a ∈ A) (hax : D.Adj a x) :
      (D.arc b x → D.arc x a) ∧ (D.arc x b → D.arc a x) := by
    have ne : a ≠ b := fun he => disjoint_left.mp P.ab ha (he.symm ▸ hb)
    have na := disjoint_left.mp P.ax ha
    have nb := disjoint_left.mp P.bx hb
    constructor
    · exact fun h => hax.resolve_left (fun h' => ne (out.2 a (P.au ha) na b (P.bu hb) nb h' h))
    · exact fun h => hax.resolve_right (fun h' => ne (out.1 a (P.au ha) na b (P.bu hb) nb h' h))
  refine ⟨?_,dirs⟩
  intro a ha c hc ha' hc'
  have na := disjoint_left.mp P.ax ha
  have nc := disjoint_left.mp P.ax hc
  rcases hbx with h | h
  · exact out.1 a (P.au ha) na c (P.au hc) nc ((dirs a ha ha').1 h) ((dirs c hc hc').1 h)
  · exact out.2 a (P.au ha) na c (P.au hc) nc ((dirs a ha ha').2 h) ((dirs c hc hc').2 h)

private theorem separate {x b c : V} (hx : x ∈ X) (hb : b ∈ B) (hc : c ∈ B)
    (hbx : D.Adj b x) (hcx : D.Adj c x) : b = c := by
  obtain ⟨a,ha,hax⟩ := P.coverA hx
  have hb' := (P.priv hx hb hbx).2 a ha hax
  have hc' := (P.priv hx hc hcx).2 a ha hax
  have nb := disjoint_left.mp P.bx hb
  have nc := disjoint_left.mp P.bx hc
  rcases hbx with h | h <;> rcases hcx with h' | h'
  · exact (P.outsideX hx).2 b (P.bu hb) nb c (P.bu hc) nc h h'
  · exact (D.asymm _ _ (hb'.1 h) (hc'.2 h')).elim
  · exact (D.asymm _ _ (hc'.1 h') (hb'.2 h)).elim
  · exact (P.outsideX hx).1 b (P.bu hb) nb c (P.bu hc) nc h h'

private theorem erase_out {b : V} (hb : b ∈ B) :
    (D.outIn X b).card + 1 = (D.outIn U b).card := by
  have hbp := (mem_inIn.mp (show b ∈ D.inIn U p by rw [←P.eqB]; exact hb)).2
  have hh : D.outIn X b = (D.outIn U b).erase p := by
    ext x
    simp only [mem_outIn,mem_erase]
    constructor
    · rintro ⟨hx,h⟩
      have hx' : x ∈ D.nonIn U p := by rw [← P.x]; exact hx
      exact ⟨(mem_nonIn.mp hx').2.1,P.xu hx,h⟩
    · rintro ⟨hne,hx,h⟩
      refine ⟨?_,h⟩
      rw [P.x]
      refine mem_nonIn.mpr ⟨hx,hne,fun h' => ?_⟩
      exact P.ht (D.hasTT_of_out hbp h ((D.adj_comm _ _).mp h'))
  rw [hh,card_erase_of_mem (mem_outIn.mpr ⟨P.hp,hbp⟩)]
  have := card_pos.mpr (show (D.outIn U b).Nonempty from ⟨p,mem_outIn.mpr ⟨P.hp,hbp⟩⟩)
  omega

/-- De cada vértice de X que recibe una flecha desde B sale una flecha
hacia un vértice distinto de A. -/
private theorem matchA {Y : Finset V} (hy : Y ⊆ X)
    (arrow : ∀ y ∈ Y, ∃ b ∈ B, D.arc b y) :
    Y.card ≤ 3 ∧ (Y.card = 3 → ∀ a ∈ A, ∃ y ∈ Y, D.arc y a) := by
  have hlo : Y.card ≤ D.between A Y := by
    have hpos (x : V) (hx : x ∈ Y) : 1 ≤ D.degIn A x := by
      obtain ⟨a,ha,hax⟩ := P.coverA (hy hx)
      exact card_pos.mpr ⟨a,mem_nbIn.mpr ⟨ha,hax⟩⟩
    have := card_nsmul_le_sum Y (D.degIn A) 1 hpos
    rw [smul_eq_mul,mul_one] at this
    exact this
  rw [symm] at hlo
  have dir (a : V) (ha : a ∈ A) (x : V) (hx : x ∈ Y) (h : D.Adj a x) : D.arc x a := by
    obtain ⟨b,hb,hb'⟩ := arrow x hx
    exact ((P.priv (hy hx) hb (Or.inl hb')).2 a ha h).1 hb'
  have only (a : V) (ha : a ∈ A) (x : V) (hx : x ∈ Y) (h : D.Adj a x) :
      ∀ v ∈ A, D.Adj v x → v = a := by
    obtain ⟨b,hb,hb'⟩ := arrow x hx
    exact fun v hv h' => (P.priv (hy hx) hb (Or.inl hb')).1 v hv a ha h' h
  have cap (a : V) (ha : a ∈ A) : D.degIn Y a ≤ 1 := by
    refine card_le_one_iff.mpr fun {x y} hx hy' => ?_
    obtain ⟨hxY,hxa⟩ := mem_nbIn.mp hx
    obtain ⟨hyY,hya⟩ := mem_nbIn.mp hy'
    have ax := (D.adj_comm _ _).mp hxa
    have ay := (D.adj_comm _ _).mp hya
    by_contra hne
    have hxy := pair D P.ai P.ax P.noAX ha (hy hxY) (hy hyY) hne
      (only a ha x hxY ax) (only a ha y hyY ay)
    exact P.ht (D.hasTT_of_in (dir a ha x hxY ax) (dir a ha y hyY ay) hxy)
  have hhi := sum_le_card_nsmul A (fun x => D.degIn Y x) 1 cap
  rw [smul_eq_mul,P.ca] at hhi
  unfold between at hlo
  refine ⟨by omega,?_⟩
  intro h3 a ha
  have hhi' := sum_le_card_nsmul (A.erase a) (D.degIn Y) 1
    (fun x hx => cap x (mem_of_mem_erase hx))
  rw [smul_eq_mul,card_erase_of_mem ha,P.ca] at hhi'
  rw [← add_sum_erase A (D.degIn Y) ha] at hlo
  change (∑ x ∈ A.erase a, D.degIn Y x) ≤ 2*1 at hhi'
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.nbIn Y a).card from
    show 0 < D.degIn Y a by omega)
  obtain ⟨hxY,hxa⟩ := mem_nbIn.mp hx
  exact ⟨x,hxY,dir a ha x hxY ((D.adj_comm _ _).mp hxa)⟩

private theorem splitB {q b : V} (hq : q ∈ B) (hb : b ∈ B) (ne : q ≠ b) :
    Disjoint (D.outIn X q) (D.outIn X b) := by
  refine disjoint_left.mpr fun x hx hx' => ne ?_
  exact P.separate (mem_outIn.mp hx).1 hq hb (Or.inl (mem_outIn.mp hx).2)
    (Or.inl (mem_outIn.mp hx').2)

private theorem outsB {q b : V} (hq : q ∈ B) (hb : b ∈ B) (ne : q ≠ b) :
    (D.outIn X q ∪ D.outIn X b).card = (D.outIn X q).card + (D.outIn X b).card ∧
    (D.outIn X q ∪ D.outIn X b).card ≤ 3 ∧
    ((D.outIn X q ∪ D.outIn X b).card = 3 →
      ∀ a ∈ A, ∃ y ∈ (D.outIn X q ∪ D.outIn X b), D.arc y a) := by
  refine ⟨card_union_of_disjoint (P.splitB hq hb ne),P.matchA
    (union_subset (D.outIn_subset X q) (D.outIn_subset X b)) ?_⟩
  intro y hy
  rcases mem_union.mp hy with h | h
  · exact ⟨q,hq,(mem_outIn.mp h).2⟩
  · exact ⟨b,hb,(mem_outIn.mp h).2⟩

private theorem lowOut {q : V} (other : ∀ z ∈ U, z ≠ q → (D.outIn U z).card = 3) : q ∈ B := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < B.card by rw [P.cb]; decide)
  by_contra hq
  have mx := other x (P.bu hx) (fun h => hq (h ▸ hx))
  have my := other y (P.bu hy) (fun h => hq (h ▸ hy))
  have h1 := P.erase_out hx
  have h2 := P.erase_out hy
  obtain ⟨h3,h4,_⟩ := P.outsB hx hy ne
  omega

end Pivot

private structure Split (U A B X : Finset V) (p q b : V) : Prop extends Pivot D U A B X p where
  qB : q ∈ B
  bB : b ∈ B
  ne : q ≠ b
  qout : (D.outIn U q).card = 2
  qin : (D.inIn U q).card = 3
  bout : (D.outIn U b).card = 3
  x6 : ∀ x ∈ X, D.degIn U x = 6
  a6 : ∀ a ∈ A, D.degIn U a = 6

namespace Split
variable {D} {U A B X : Finset V} {p q b : V} (P : Split D U A B X p q b)
include P

private theorem qb : B = {q,b} := by
  refine (eq_of_subset_of_card_le (show ({q,b} : Finset V) ⊆ B from
    insert_subset P.qB (singleton_subset_iff.mpr P.bB)) ?_).symm
  rw [P.cb,card_pair P.ne]

private theorem atQ : (D.outIn X q).card = 1 := by
  have := P.erase_out P.qB
  rw [P.qout] at this
  omega

private theorem atB : (D.outIn X b).card = 2 := by
  have := P.erase_out P.bB
  rw [P.bout] at this
  omega

private theorem total : D.degIn X q + D.degIn X b = 5 := by
  have h16 := between_self_eq_32 P.ht P.noX P.cx
  rw [D.between_self] at h16
  have hs : (∑ x ∈ A, D.degIn U x) = 18 := by
    rw [sum_congr rfl P.a6,sum_const,smul_eq_mul,P.ca]
  have hc := (cost D P.hp P.ht).2
  rw [←P.a,←P.eqB,←P.x,P.cb,hs,P.he,symm,P.qb] at hc
  unfold between at hc
  rw [sum_pair P.ne] at hc
  omega

private theorem xPair {x : V} (hx : x ∈ X) :
    D.degIn A x + D.degIn B x = 2 := by
  have hp := (mem_nonIn.mp (show x ∈ D.nonIn U p by rw [← P.x]; exact hx)).2.2
  have hs := D.degIn_split U (fun h : D.Adj p x => hp ((D.adj_comm _ _).mp h))
  rw [← P.a,← P.eqB,← P.x, P.x6 x hx,degIn_eq_four P.ht P.noX P.cx hx] at hs
  omega

private theorem missed {y c : V} (hy : y ∈ X) (hc : c ∈ B) (hyc : D.arc y c) :
    ∃ a ∈ A, D.arc a y ∧
      ∃ r ∈ X, D.arc y r ∧ D.arc r a ∧
        ∃ d ∈ B, d ≠ c ∧ D.arc d r := by
  obtain ⟨a,ha,hay⟩ := P.coverA hy
  obtain ⟨uniq,dir⟩ := P.priv hy hc (Or.inr hyc)
  have ha' := (dir a ha hay).2 hyc
  obtain ⟨hcnt,_,all⟩ := P.outsB P.qB P.bB P.ne
  rw [P.atQ,P.atB] at hcnt
  obtain ⟨r,hr,hra⟩ := all hcnt a ha
  obtain ⟨d,hd,hdr⟩ : ∃ d ∈ B, D.arc d r := by
    rcases mem_union.mp hr with h | h
    · exact ⟨q,P.qB,(mem_outIn.mp h).2⟩
    · exact ⟨b,P.bB,(mem_outIn.mp h).2⟩
  have hrX := (union_subset (D.outIn_subset X q) (D.outIn_subset X b)) hr
  have adj := pair D P.ai P.ax P.noAX ha hy hrX
    (fun h => D.asymm _ _ ha' (h.symm ▸ hra))
    (fun v hv h => uniq v hv a ha h hay)
    (fun v hv h => (P.priv hrX hd (Or.inl hdr)).1 v hv a ha h (Or.inr hra))
  have hyr := adj.resolve_right (fun h => P.ht ⟨r,a,y,hra,ha',h⟩)
  exact ⟨a,ha,ha',r,hrX,hyr,hra,d,hd,fun h => P.ht ⟨y,c,r,hyc,h ▸ hdr,hyr⟩,hdr⟩

/-- El predecesor alto de p recibe como máximo una flecha desde X. -/
private theorem bSmall : (D.inIn X b).card ≤ 1 := by
  refine card_le_one_iff.mpr fun {x y} hx hy => ?_
  obtain ⟨hxX,hxb⟩ := mem_inIn.mp hx
  obtain ⟨hyX,hyb⟩ := mem_inIn.mp hy
  obtain ⟨a,ha,hax,r,hr,hxr,hra,d,hd,hdb,hdr⟩ := P.missed hxX P.bB hxb
  obtain ⟨c,hc,hcy,s,hs,hys,hsc,e,he,heb,hes⟩ := P.missed hyX P.bB hyb
  rw [P.qb,mem_insert,mem_singleton] at hd he
  have hq : d = q := hd.resolve_right hdb
  have heq : e = q := he.resolve_right heb
  subst d e
  have hrs := card_le_one_iff.mp P.atQ.le (mem_outIn.mpr ⟨hr,hdr⟩) (mem_outIn.mpr ⟨hs,hes⟩)
  subst s
  have hac := (P.outsideX hr).1 a (P.au ha) (disjoint_left.mp P.ax ha)
    c (P.au hc) (disjoint_left.mp P.ax hc) hra hsc
  subst c
  by_contra hne
  have hxy := pair D P.ai P.ax P.noAX ha hxX hyX hne
    (fun v hv h => (P.priv hxX P.bB (Or.inr hxb)).1 v hv a ha h (Or.inl hax))
    (fun v hv h => (P.priv hyX P.bB (Or.inr hyb)).1 v hv a ha h (Or.inl hcy))
  exact P.ht (D.hasTT_of_out hax hcy hxy)

private theorem cy : (D.nonIn U q).card = 8 := by
  have h := D.card_eq_of_mem (P.bu P.qB)
  rw [P.hu,P.qout,P.qin] at h
  omega

private theorem toY {x : V} (hx : x ∈ X) (h : ¬ D.Adj q x) :
    x ∈ D.nonIn U q := by
  have neq : x ≠ q := fun e => disjoint_left.mp P.bx P.qB (e ▸ hx)
  exact mem_nonIn.mpr ⟨P.xu hx,neq,fun h' => h ((D.adj_comm _ _).mp h')⟩

private theorem bxY : D.outIn X b ⊆ D.nonIn U q := by
  intro x hx
  obtain ⟨hx',hb⟩ := mem_outIn.mp hx
  exact P.toY hx' (fun h => P.ne (P.separate hx' P.qB P.bB h (Or.inl hb)))

private theorem hitB {x : V} (hx : x ∈ D.nonIn U q) (hb : ¬ D.Adj b x) :
    ∃ w ∈ D.outIn X b, D.Adj w x := by
  by_contra! h
  have nx : x ∉ D.outIn X b := fun h' => hb (Or.inl (mem_outIn.mp h').2)
  have hc := (P.hn.nonIn (P.bu P.qB)).card_lt (insert_subset hx P.bxY)
    (isIndep_insert (isIndep_outIn P.ht X b) h)
  rw [card_insert_of_notMem nx,P.atB] at hc
  omega

private theorem triple :
    ∃ M : Finset V, M.card = 3 ∧ M ⊆ X ∧
      (∀ m ∈ M, ∀ c ∈ B, ¬ D.Adj c m) ∧ (∀ m ∈ M, ∀ n ∈ M, m ≠ n → D.Adj m n) := by
  let T := D.nbIn X q ∪ D.nbIn X b
  let M := X \ T
  have hT : T ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have hM : M ⊆ X := sdiff_subset
  have h5 : T.card = 5 := by
    have d : Disjoint (D.nbIn X q) (D.nbIn X b) := by
      refine disjoint_left.mpr fun x hx hx' => P.ne ?_
      exact P.separate (mem_nbIn.mp hx).1 P.qB P.bB
        ((D.adj_comm _ _).mp (mem_nbIn.mp hx).2) ((D.adj_comm _ _).mp (mem_nbIn.mp hx').2)
    exact (card_union_of_disjoint d).trans P.total
  have h3 : M.card = 3 := by
    have eq := card_sdiff_add_card_eq_card hT
    change M.card + T.card = X.card at eq
    rw [P.cx,h5] at eq
    omega
  have avoid (m : V) (hm : m ∈ M) (c : V) (hc : c ∈ B) (h : D.Adj c m) : False := by
    have hm' := mem_nbIn.mpr ⟨hM hm,(D.adj_comm _ _).mp h⟩
    apply (mem_sdiff.mp hm).2
    rw [P.qb,mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact mem_union_left _ hm'
    · exact mem_union_right _ hm'
  exact ⟨M,h3,hM,avoid,fun m hm n hn hne => avoidPair D P.hn P.bu P.xu P.bi P.bx P.cb
    (hM hm) (hM hn) hne (avoid m hm) (avoid n hn)⟩

end Split

private structure Triple (U A B X M : Finset V) (p q b : V) : Prop
    extends Split D U A B X p q b where
  cm : M.card = 3
  mx : M ⊆ X
  miss : ∀ m ∈ M, ∀ c ∈ B, ¬ D.Adj c m
  cl : ∀ m ∈ M, ∀ n ∈ M, m ≠ n → D.Adj m n

namespace Triple
variable {D} {U A B X M : Finset V} {p q b : V} (P : Triple D U A B X M p q b)
include P

private theorem my : M ⊆ D.nonIn U q :=
  fun x hx => P.toY (P.mx hx) (P.miss x hx q P.qB)

private theorem pairA {m : V} (hm : m ∈ M) : (D.nbIn A m).card = 2 := by
  have em : (D.nbIn B m) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
    exact P.miss m hm v (mem_nbIn.mp hv).1 (mem_nbIn.mp hv).2
  have eq := P.xPair (P.mx hm)
  rwa [degIn,degIn,em,card_empty,add_zero] at eq

/-- El trío de vértices sin contacto con B forma un ciclo. Cada vértice
del trío toca al menos un vértice de A adyacente a q. -/
private theorem hitA {m : V} (hm : m ∈ M) : ∃ a ∈ D.nbIn A q, D.Adj a m := by
  by_contra! h
  let Y := D.nonIn U q
  obtain ⟨w,hw,hwm⟩ := P.hitB (P.my hm) (P.miss m hm b P.bB)
  have wa : w ∉ D.nbIn A m :=
    fun hw' => disjoint_left.mp P.ax (mem_nbIn.mp hw').1 (mem_outIn.mp hw).1
  have wm : w ∉ M := fun hw' => P.miss w hw' b P.bB (Or.inl (mem_outIn.mp hw).2)
  have hd : Disjoint (M.erase m) (D.nbIn A m) := disjoint_left.mpr fun x hx hx' =>
    disjoint_left.mp P.ax (mem_nbIn.mp hx').1 (P.mx (mem_of_mem_erase hx))
  have sub : insert w (M.erase m ∪ D.nbIn A m) ⊆ D.nbIn Y m := by
    apply insert_subset (mem_nbIn.mpr ⟨P.bxY hw,hwm⟩)
    refine union_subset (fun x hx => mem_nbIn.mpr ⟨P.my (mem_of_mem_erase hx),
      P.cl x (mem_of_mem_erase hx) m hm (mem_erase.mp hx).1⟩) ?_
    intro x hx
    obtain ⟨hx',hxm⟩ := mem_nbIn.mp hx
    have neq : x ≠ q := fun e => disjoint_left.mp P.ab hx' (e.symm ▸ P.qB)
    have xy : x ∈ Y := mem_nonIn.mpr ⟨P.au hx',neq,fun h' =>
      h x (mem_nbIn.mpr ⟨hx',h'⟩) hxm⟩
    exact mem_nbIn.mpr ⟨xy,hxm⟩
  have nw : w ∉ M.erase m ∪ D.nbIn A m := fun hw' =>
    (mem_union.mp hw').elim (fun k => wm (mem_of_mem_erase k)) wa
  have k := card_le_card sub
  have k4 : (D.nbIn Y m).card = 4 :=
    degIn_eq_four P.ht (P.hn.nonIn (P.bu P.qB)) P.cy (P.my hm)
  rw [card_insert_of_notMem nw,card_union_of_disjoint hd,card_erase_of_mem hm,
    P.cm,P.pairA hm,k4] at k
  omega

private theorem twoA : 2 ≤ (D.nbIn A q).card := by
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < M.card by rw [P.cm]; decide)
  obtain ⟨a,ha,_⟩ := P.hitA hm
  obtain ⟨n,hn,hn'⟩ := omitOne D P.ht P.cm P.cl a
  obtain ⟨s,hs,hsn⟩ := P.hitA hn
  exact one_lt_card.mpr ⟨a,ha,s,hs,fun h => hn' (h.symm ▸ hsn)⟩

private theorem fromX : (D.inIn X q).card = 1 ∧ (D.inIn X b).card = 1 := by
  have sub : D.nbIn A q ∪ D.inIn X q ⊆ D.inIn U q := by
    refine union_subset ?_ (filter_subset_filter _ P.xu)
    intro a ha
    obtain ⟨ha',haq⟩ := mem_nbIn.mp ha
    have hpa := (mem_outIn.mp (show a ∈ D.outIn U p by rw [←P.a]; exact ha')).2
    have hqp := (mem_inIn.mp (show q ∈ D.inIn U p by rw [←P.eqB]; exact P.qB)).2
    exact mem_inIn.mpr ⟨P.au ha',haq.resolve_right (not_arc_of_in_of_out P.ht hpa hqp)⟩
  have hd : Disjoint (D.nbIn A q) (D.inIn X q) :=
    P.ax.mono (filter_subset _ _) (filter_subset _ _)
  have k := card_le_card sub
  rw [card_union_of_disjoint hd,P.qin] at k
  have eq := P.total
  rw [D.degIn_eq,D.degIn_eq,P.atQ,P.atB] at eq
  have ka := P.twoA
  have kb := P.bSmall
  omega

private theorem seeBoth {m : V} (hm : m ∈ M) :
    (∃ x ∈ A, D.arc m x) ∧ (∃ x ∈ A, D.arc x m) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp
    (show 1 < (D.nbIn A m).card by rw [P.pairA hm]; decide)
  obtain ⟨hx',hxm⟩ := mem_nbIn.mp hx
  obtain ⟨hy',hym⟩ := mem_nbIn.mp hy
  obtain ⟨fo,fi⟩ := P.outsideX (P.mx hm)
  have nx := disjoint_left.mp P.ax hx'
  have ny := disjoint_left.mp P.ax hy'
  rcases hxm with h | h <;> rcases hym with k | k
  · exact (ne (fi x (P.au hx') nx y (P.au hy') ny h k)).elim
  · exact ⟨⟨y,hy',k⟩,⟨x,hx',h⟩⟩
  · exact ⟨⟨x,hx',h⟩,⟨y,hy',k⟩⟩
  · exact (ne (fo x (P.au hx') nx y (P.au hy') ny h k)).elim

/-- El único predecesor de q en X no ve el trío. Para cada m del trío
los dos no vecindarios de tamaño ocho, en p y en q, no dejan sitio para
dos contactos exteriores con la misma orientación en m. -/
private theorem away {z : V} (hz : z ∈ X) (hzq : D.arc z q) :
    M ⊆ D.nonIn X z := by
  obtain ⟨a,ha,haz,_⟩ := P.missed hz P.qB hzq
  have ha0 : a ∈ A \ D.nbIn A q := by
    refine mem_sdiff.mpr ⟨ha,fun h => ?_⟩
    have hpa := (mem_outIn.mp (show a ∈ D.outIn U p by rw [←P.a]; exact ha)).2
    have hqp := (mem_inIn.mp (show q ∈ D.inIn U p by rw [←P.eqB]; exact P.qB)).2
    have haq := (mem_nbIn.mp h).2.resolve_right (not_arc_of_in_of_out P.ht hpa hqp)
    exact P.ht ⟨a,z,q,haz,hzq,haq⟩
  have nz : z ∉ D.nonIn U q := fun h => (mem_nonIn.mp h).2.2 (Or.inl hzq)
  have one : (A \ D.nbIn A q).card ≤ 1 := by
    have eq := card_sdiff_add_card_eq_card (show D.nbIn A q ⊆ A from filter_subset _ _)
    have ca := P.ca
    have k := P.twoA
    omega
  have noY (x : V) (hx : x ∈ A) (hn : ¬ D.Adj x z) : x ∉ D.nonIn U q := by
    intro hy
    have hx0 : x ∈ A \ D.nbIn A q := mem_sdiff.mpr ⟨hx,fun h =>
      (mem_nonIn.mp hy).2.2 (mem_nbIn.mp h).2⟩
    have eq := card_le_one_iff.mp one hx0 ha0
    exact hn (Or.inl (eq.symm ▸ haz))
  intro m hm
  obtain ⟨fo,fi⟩ := outside D P.ht P.hn (D.nonIn_subset U q)
    (P.hn.nonIn (P.bu P.qB)) P.cy (P.my hm)
  refine mem_nonIn.mpr ⟨P.mx hm,fun e => nz (e ▸ P.my hm),?_⟩
  rintro (h|h)
  · obtain ⟨x,hx,hmx⟩ := (P.seeBoth hm).1
    have nx := noY x hx (fun h' => P.ht (D.hasTT_of_out hmx h h'))
    have e := fo x (P.au hx) nx z (P.xu hz) nz hmx h
    exact disjoint_left.mp P.ax hx (e.symm ▸ hz)
  · obtain ⟨x,hx,hxm⟩ := (P.seeBoth hm).2
    have nx := noY x hx (fun h' => P.ht (D.hasTT_of_in hxm h h'))
    have e := fi x (P.au hx) nx z (P.xu hz) nz hxm h
    exact disjoint_left.mp P.ax hx (e.symm ▸ hz)

private theorem allOther {z : V} (hz : z ∈ X) (hzq : D.arc z q)
    {w c : V} (hw : w ∈ X) (hc : c ∈ B) (hadj : D.Adj c w)
    (hne : w ≠ z) : D.Adj w z := by
  have eq : M = D.nonIn X z := by
    refine eq_of_subset_of_card_le (P.away hz hzq) ?_
    have h := D.card_eq_of_mem hz
    have k := degIn_eq_four P.ht P.noX P.cx hz
    rw [D.degIn_eq] at k
    rw [P.cx] at h
    rw [P.cm]
    omega
  by_contra h
  have hwM : w ∈ M := by rw [eq]; exact mem_nonIn.mpr ⟨hw,hne,h⟩
  exact P.miss w hwM c hc hadj

private theorem impossible : False := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D.inIn X q).card by rw [P.fromX.1]; decide)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (D.inIn X b).card by rw [P.fromX.2]; decide)
  obtain ⟨hz',hzq⟩ := mem_inIn.mp hz
  obtain ⟨hw',hwb⟩ := mem_inIn.mp hw
  obtain ⟨_,_,_,r,hr,hwr,_,d,hd,hdb,hdr⟩ := P.missed hw' P.bB hwb
  rw [P.qb,mem_insert,mem_singleton] at hd
  have hq : d = q := hd.resolve_right hdb
  subst d
  have diff (x : V) (hx : x ∈ X) (hb : D.Adj b x) : x ≠ z := by
    intro h
    subst x
    exact P.ne (P.separate hx P.qB P.bB (Or.inr hzq) hb)
  have rwz := P.allOther hz' hzq hr P.qB (Or.inl hdr)
    (fun h => D.asymm _ _ hzq (h ▸ hdr))
  have hrz := rwz.resolve_right (fun k => P.ht ⟨z,q,r,hzq,hdr,k⟩)
  have wwz := P.allOther hz' hzq hw' P.bB (Or.inr hwb) (diff w hw' (Or.inr hwb))
  have hzw := wwz.resolve_left (fun k => P.ht ⟨w,r,z,hwr,hrz,k⟩)
  have nw : w ∉ D.outIn X b := fun h => D.asymm _ _ hwb (mem_outIn.mp h).2
  apply P.noX (insert w (D.outIn X b)) (insert_subset hw' (D.outIn_subset X b))
  · rw [card_insert_of_notMem nw,P.atB]
  apply isIndep_insert (isIndep_outIn P.ht X b)
  intro x hx h
  obtain ⟨hx',hbx⟩ := mem_outIn.mp hx
  have hxz := P.allOther hz' hzq hx' P.bB (Or.inl hbx) (diff x hx' (Or.inl hbx))
  have hxw := h.resolve_right (fun k => P.ht ⟨w,b,x,hwb,hbx,k⟩)
  exact P.ht (D.hasTT_of_in hxw hzw hxz)
end Triple

theorem impossible (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 14) (he : D.arcsIn U = 41) : False := by
  obtain ⟨p,hp,p2,rp⟩ := exceptOne hu (fun x => (D.inIn U x).card)
    ((D.sum_card_inIn U).trans he) (fun _ hx => (local_bounds ht hn forces_3_9 hx).2.1)
  obtain ⟨q,hq,q2,rq⟩ := exceptOne hu (fun x => (D.outIn U x).card)
    ((D.sum_card_outIn U).trans he) (fun _ hx => (local_bounds ht hn forces_3_9 hx).1)
  have hp5 := (degIn_five_or_six ht hn hu hp).1
  rw [D.degIn_eq] at hp5
  have ne : p ≠ q := by intro e; subst q; omega
  have po := rq p hp ne
  have px : (D.nonIn U p).card = 8 := by have := D.card_eq_of_mem hp; omega
  have P : Pivot D U (D.outIn U p) (D.inIn U p) (D.nonIn U p) p :=
    ⟨ht,hn,hu,he,hp,rfl,rfl,rfl,po,p2,px⟩
  have hB := P.lowOut rq
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (D.inIn U p).card by omega)
  obtain ⟨b,hb,hbq⟩ : ∃ b ∈ D.inIn U p, q ≠ b := by
    by_cases h : q = x
    · exact ⟨y,hy,h ▸ hxy⟩
    · exact ⟨x,hx,h⟩
  have h6 (x : V) (hx : x ∈ U) (h1 : x ≠ p) (h2 : x ≠ q) : D.degIn U x = 6 := by
    rw [D.degIn_eq,rq x hx h2,rp x hx h1]
  have F : Split D U (D.outIn U p) (D.inIn U p) (D.nonIn U p) p q b := by
    refine ⟨P,hB,hb,hbq,q2,rp q hq ne.symm,rq b (P.bu hb) hbq.symm,?_,?_⟩
    · exact fun x hx => h6 x (P.xu hx) (mem_nonIn.mp hx).2.1
        (fun e => disjoint_right.mp P.bx hx (e.symm ▸ hB))
    · exact fun x hx => h6 x (P.au hx) (fun e => D.irrefl p (e ▸ (mem_outIn.mp hx).2))
        (fun e => disjoint_left.mp P.ab hx (e.symm ▸ hB))
  obtain ⟨M,cm,mx,miss,cl⟩ := F.triple
  exact (Triple.mk F cm mx miss cl).impossible

end Fourteen

theorem mejora14 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 14) : 42 ≤ D.arcsIn U := by
  have h := density14 D U ht hn hu
  by_contra! h'
  exact Fourteen.impossible D U ht hn hu (by omega)

set_option maxHeartbeats 800000 in
/-- En orden doce, veinticinco arcos obligan a que todos los vecinos
de los vértices de grado cuatro tengan también grado cuatro. -/
theorem mejora12 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 4)
    (hu : U.card = 12) : 26 ≤ D.arcsIn U := by
  by_contra! h
  have min3 (x : V) (hx : x ∈ U) : 3 ≤ D.degIn U x := by
    obtain ⟨_,_,h1,h2⟩ := local_bounds ht hn forces_3_9 hx
    rw [D.degIn_eq]
    omega
  have aux {v : V} (hv : v ∈ U) {d : ℕ} (dv : D.degIn U v = d)
      (d3 : 3 ≤ d) (d4 : d ≤ 4) (dm : ∀ x ∈ U, d ≤ D.degIn U x) :
      d = 4 ∧ D.arcsIn U = 25 ∧ (∀ x ∈ U, D.Adj x v → D.degIn U x = 4) := by
    let A := D.outIn U v
    let B := D.inIn U v
    let X := D.nonIn U v
    obtain ⟨ha,hb,_,hc⟩ := local_bounds ht hn forces_3_9 hv
    change A.card ≤ 3 at ha
    change B.card ≤ 3 at hb
    change U.card = 1 + A.card + B.card + X.card at hc
    rw [D.degIn_eq] at dv
    change A.card + B.card = d at dv
    have hX : D.NoIndepIn X 3 := hn.nonIn hv
    have lowX : 11 ≤ D.arcsIn X := by
      have low (x : V) (hx : x ∈ X) : 3 ≤ D.degIn X x := by
        obtain ⟨_,_,h1,h2⟩ := local_bounds ht hX forces_2_4 hx
        rw [D.degIn_eq]
        omega
      have m := card_nsmul_le_sum X (D.degIn X) 3 low
      change X.card * 3 ≤ D.between X X at m
      rw [D.between_self] at m
      omega
    have hiX (h3 : d = 3) : D.arcsIn X = 16 := by
      have m := between_self_eq_32 ht hX (by omega)
      rw [D.between_self] at m
      omega
    have cut (S : Finset V) (su : S ⊆ U) (hi : D.IsIndep S) (hd : Disjoint S X) :
        (S.card = 3 → 2*X.card ≤ D.between S X + 6) ∧
        (S.card = 2 → X.card ≤ D.between S X + 3) := by
      have hsu := hn.mono (union_subset su (D.nonIn_subset U v))
      constructor
      · intro hh
        have := lemma2 ht hi hd (by rw [hh]; exact hsu)
        omega
      · intro hh
        exact lemma2' ht forces_2_4 hi hd (by rw [hh]; exact hsu)
    obtain ⟨a3,a2⟩ := cut A (D.outIn_subset _ _) (isIndep_outIn ht _ _) (D.disjoint_outIn_nonIn _ _)
    obtain ⟨b3,b2⟩ := cut B (D.inIn_subset _ _) (isIndep_inIn ht _ _) (D.disjoint_inIn_nonIn _ _)
    have lb (S : Finset V) (su : S ⊆ U) :
        (S.card = 1 → d ≤ ∑ x ∈ S, D.degIn U x) ∧
        (S.card = 2 → 2*d ≤ ∑ x ∈ S, D.degIn U x) := by
      have l := card_nsmul_le_sum S (fun x => D.degIn U x) d (fun x hx => dm x (su hx))
      rw [smul_eq_mul] at l
      constructor <;> intro k <;> rw [k] at l <;> omega
    obtain ⟨u1,u2⟩ := lb A (D.outIn_subset _ _)
    obtain ⟨v1,v2⟩ := lb B (D.inIn_subset _ _)
    obtain ⟨ca,cb⟩ := cost D hv ht
    change D.arcsIn U = D.arcsIn X + A.card + D.between A X + (∑ x ∈ B, D.degIn U x) at ca
    change D.arcsIn U = D.arcsIn X + B.card + D.between B X + (∑ x ∈ A, D.degIn U x) at cb
    have h4 : d = 4 := by
      clear u2 v2
      by_contra! hne
      have h3 : d = 3 := by omega
      specialize hiX h3
      omega
    clear hiX
    have kA : A.card = 2 := by omega
    have kB : B.card = 2 := by omega
    clear a3 b3 u1 v1
    specialize a2 kA
    specialize b2 kB
    specialize u2 kA
    specialize v2 kB
    refine ⟨h4,by omega,?_⟩
    intro x hx hxv
    have k (S : Finset V) (su : S ⊆ U) (ks : S.card = 2) (hxS : x ∈ S)
        (hs : ∑ y ∈ S, D.degIn U y ≤ 8) : D.degIn U x = 4 := by
      have l := card_nsmul_le_sum (S.erase x) (fun y => D.degIn U y) d
        (fun y hy => dm y (su (mem_of_mem_erase hy)))
      rw [smul_eq_mul,card_erase_of_mem hxS,ks] at l
      rw [←add_sum_erase S (D.degIn U) hxS] at hs
      have := dm x hx
      omega
    rcases hxv with r | r
    · exact k B (D.inIn_subset _ _) kB (mem_inIn.mpr ⟨hx,r⟩) (by omega)
    · exact k A (D.outIn_subset _ _) kA (mem_outIn.mpr ⟨hx,r⟩) (by omega)
  have min4 (x : V) (hx : x ∈ U) : 4 ≤ D.degIn U x := by
    by_contra! bad
    have := min3 x hx
    have e := (aux hx (show D.degIn U x = 3 by omega) (by decide) (by decide) min3).1
    omega
  have eU := D.between_self U
  unfold between at eU
  obtain ⟨v,hv,hv4⟩ : ∃ v ∈ U, D.degIn U v = 4 := by
    by_contra! he
    have l := card_nsmul_le_sum U (fun x => D.degIn U x) 5 (fun x hx => by
      have := min4 x hx
      have := he x hx
      omega)
    rw [smul_eq_mul,hu] at l
    omega
  have e25 := (aux hv hv4 (by decide) (by decide) min4).2.1
  obtain ⟨u,hu',hu5⟩ : ∃ u ∈ U, D.degIn U u ≠ 4 := by
    by_contra! he
    rw [sum_congr rfl he,sum_const,smul_eq_mul,hu] at eU
    omega
  let H := U.filter fun x => D.degIn U x ≠ 4
  have h2 : H.card ≤ 2 := by
    have l : ∑ x ∈ U, (4 + if D.degIn U x ≠ 4 then 1 else 0) ≤ ∑ x ∈ U, D.degIn U x :=
      sum_le_sum fun x hx => by have := min4 x hx; split_ifs <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,hu,←card_filter] at l
    unfold H
    omega
  have sub : D.nbIn U u ⊆ H := by
    intro x hx
    obtain ⟨hx',hxu⟩ := mem_nbIn.mp hx
    exact mem_filter.mpr ⟨hx',fun h4 => hu5 ((aux hx' h4 (by decide) (by decide) min4).2.2
      u hu' ((D.adj_comm _ _).mp hxu))⟩
  have k : D.degIn U u ≤ H.card := card_le_card sub
  have := min4 u hu'
  omega

end K63.Puro

#print axioms K63.Puro.mejora12
#print axioms K63.Puro.mejora14
