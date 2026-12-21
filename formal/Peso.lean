import Promedio

/-!
Masa del exceso de grado. Para un independiente máximo en los vértices
de grado mínimo, se acotan simultáneamente el número y la suma de pesos
de los vértices que no puede alcanzar.
-/
namespace K63.Peso
open Finset OGraph Puro Direct
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 1500000

private theorem cover (S : Finset V) (J : V → Finset V) (w : V → ℕ) :
    ∑ y ∈ S.biUnion J, w y ≤ ∑ u ∈ S, ∑ y ∈ J u, w y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [biUnion_insert, sum_insert hx]
    have h : (∑ y ∈ J x ∪ S.biUnion J, w y) + (∑ y ∈ J x ∩ S.biUnion J, w y) = (∑ y ∈ J x, w y) + (∑ y ∈ S.biUnion J, w y) := sum_union_inter
    omega

/-- La suma de los pesos de los vecinos de cada vértice mínimo es ≤ t.
Existe un entero r, tamaño del mayor independiente entre los mínimos,
que satisface simultáneamente tres restricciones. -/
theorem weighted {p d t : ℕ} {K : ℕ → ℕ} (U : Finset V)
    (ht : ¬ D.HasTT) (hn : D.NoIndepIn U (p+1))
    (hK : ∀ i, 1 ≤ i → i ≤ p → Forces i (K i))
    (v : V) (hv : v ∈ U) (hd : D.degIn U v = d)
    (hmin : ∀ y ∈ U, d ≤ D.degIn U y)
    (htop : ∀ x ∈ U, D.degIn U x = d →
      ∑ y ∈ D.nbIn U x, (D.degIn U y - d) ≤ t) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ p ∧ d ≤ 2*r+t ∧
      (r < p → U.card + 2 ≤ K (r+1) + K (p+1-r) + r*t) ∧
      2*D.arcsIn U ≤ U.card*d + r*t + (K (p+1-r)-1)*(2*p-d) := by
  let L := U.filter fun y => D.degIn U y = d
  let H := U \ L
  let w := fun y => D.degIn U y - d
  have lu : L ⊆ U := filter_subset _ _
  have hu : H ⊆ U := sdiff_subset
  have vl : v ∈ L := mem_filter.mpr ⟨hv,hd⟩
  have hex : ∃ k, ∃ S : Finset V, S ⊆ L ∧ D.IsIndep S ∧ L.card-S.card=k :=
    ⟨_,∅,empty_subset _,D.isIndep_empty,rfl⟩
  obtain ⟨S,sl,si,hs⟩ := Nat.find_spec hex
  have maximal {T : Finset V} (tl : T ⊆ L) (ti : D.IsIndep T) : T.card ≤ S.card := by
    have := Nat.find_min' hex ⟨T,tl,ti,rfl⟩
    have := card_le_card tl
    omega
  have spos : 1 ≤ S.card := by
    have hh := maximal (singleton_subset_iff.mpr vl) (by
      intro x hx y hy; simp only [mem_singleton] at hx hy; rw [hx,hy]; exact D.irrefl v)
    rwa [card_singleton] at hh
  have ss := hn.card_lt (sl.trans lu) si
  have sb : S.card ≤ p := by omega
  have localH (u : V) (hul : u ∈ L) : ∑ y ∈ D.nbIn H u, w y ≤ t :=
    le_trans (sum_le_sum_of_subset (filter_subset_filter _ hu))
      (htop u (lu hul) (mem_filter.mp hul).2)
  have contacts (u : V) (hul : u ∈ L) : (D.nbIn H u).card ≤ t := by
    have hw (y : V) (hy : y ∈ D.nbIn H u) : 1 ≤ w y := by
      obtain ⟨hU,hL⟩ := mem_sdiff.mp (mem_nbIn.mp hy).1
      have hh : D.degIn U y ≠ d := fun h => hL (mem_filter.mpr ⟨hU,h⟩)
      have := hmin y hU
      unfold w
      omega
    simpa only [smul_eq_mul,mul_one] using
      (card_nsmul_le_sum _ _ _ hw).trans (localH u hul)
  have nd : d ≤ 2*S.card+t := by
    have sub : D.nbIn U v ⊆ D.nbIn L v ∪ D.nbIn H v := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_nbIn.mp hx
      by_cases hl : x ∈ L
      · exact mem_union_left _ (mem_nbIn.mpr ⟨hl,hx2⟩)
      · exact mem_union_right _ (mem_nbIn.mpr ⟨mem_sdiff.mpr ⟨hx1,hl⟩,hx2⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    change D.degIn U v ≤ D.degIn L v + (D.nbIn H v).card at h
    rw [D.degIn_eq L] at h
    have ha := maximal (D.outIn_subset L v) (isIndep_outIn ht L v)
    have hb := maximal (D.inIn_subset L v) (isIndep_inIn ht L v)
    have := contacts v vl
    omega
  let B := S.biUnion (D.nbIn H)
  have bh : B ⊆ H := by
    intro x hx
    obtain ⟨u,_,h⟩ := mem_biUnion.mp hx
    exact (mem_nbIn.mp h).1
  have free : D.NoIndepIn (H \ B) (p+1-S.card) := by
    intro T hT hcard hi
    have tj : T ⊆ H := hT.trans sdiff_subset
    have dis : Disjoint S T := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (tj hy)).2 (sl hx)
    have sep (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ T) : ¬ D.Adj y x := by
      intro h
      exact (mem_sdiff.mp (hT hy)).2 (mem_biUnion.mpr ⟨x,hx,mem_nbIn.mpr ⟨tj hy,h⟩⟩)
    apply hn (S ∪ T) (union_subset (sl.trans lu) (tj.trans hu)) (by
      rw [card_union_of_disjoint dis]; omega)
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact si x hx y hy hxy
    · exact sep x hx y hy (Or.inr hxy)
    · exact sep y hy x hx (Or.inl hxy)
    · exact hi x hx y hy hxy
  have rest := free.card_lt_of_forces ht (hK _ (by omega) (by omega))
  refine ⟨S.card,spos,sb,nd,?_,?_⟩
  · intro sm
    have no : D.NoIndepIn L (S.card+1) := by
      intro T tl tc ti
      have := maximal tl ti
      omega
    have nl := no.card_lt_of_forces ht (hK _ (by omega) sm)
    have hbad : B.card ≤ S.card*t := by
      refine le_trans card_biUnion_le ?_
      simpa only [smul_eq_mul] using sum_le_card_nsmul S (fun u => (D.nbIn H u).card) t
        (fun u h => contacts u (sl h))
    have h1 := card_sdiff_add_card_eq_card bh
    have h2 : H.card + L.card = U.card := card_sdiff_add_card_eq_card lu
    omega
  · have hb : ∑ y ∈ B, w y ≤ S.card*t := by
      refine (cover S (D.nbIn H) w).trans ?_
      simpa only [smul_eq_mul] using sum_le_card_nsmul S
        (fun u => ∑ y ∈ D.nbIn H u, w y) t (fun u h => localH u (sl h))
    have hmax (y : V) (_ : y ∈ H \ B) : w y ≤ 2*p-d := by
      have h1 := hn.card_lt (D.outIn_subset U y) (isIndep_outIn ht U y)
      have h2 := hn.card_lt (D.inIn_subset U y) (isIndep_inIn ht U y)
      unfold w
      rw [D.degIn_eq]
      omega
    have hr := sum_le_card_nsmul _ _ _ hmax
    rw [smul_eq_mul] at hr
    have hr' := hr.trans (Nat.mul_le_mul_right (2*p-d)
      (by omega : (H \ B).card ≤ K (p+1-S.card)-1))
    have sum := sum_sdiff (f:=w) bh
    have hs0 : ∑ y ∈ H, w y = ∑ y ∈ U, w y := by
      apply sum_subset hu
      intro x hx h
      have hl : x ∈ L := by by_contra hl; exact h (mem_sdiff.mpr ⟨hx,hl⟩)
      exact Nat.sub_eq_zero_of_le (mem_filter.mp hl).2.le
    have hdeg := sum_congr (s₁:=U) (s₂:=U) rfl (fun x hx =>
      show w x + d = D.degIn U x from Nat.sub_add_cancel (hmin x hx))
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hdeg
    have hh : (∑ x ∈ U, D.degIn U x) = 2*D.arcsIn U := D.between_self U
    linarith only [hh,hdeg,hs0,sum,hr',hb]

end K63.Peso
