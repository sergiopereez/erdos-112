import Corte20
import Extra77
import Mejora29
import PesoFin

namespace K63.Puro
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

namespace Ciento

private def f (m : ℕ) :=
  if m = 22 then 88 else if m = 21 then 77 else if m = 20 then 67 else 0

private def K (i : ℕ) :=
  if i = 1 then 1 else if i = 2 then 4 else if i = 3 then 9 else if i = 4 then 15 else 23

private theorem valid : Valid 5 f := by
  intro V D U ht hn
  unfold f
  split_ifs with h22 h21 h20
  · exact density22 D U ht hn h22
  · exact extra77 D U ht hn h21 (fun X nx => ⟨mejora12 D X ht nx,mejora14 D X ht nx⟩)
  · exact extra20 D U ht hn h20
  · exact Nat.zero_le _

private theorem small : ∀ i, 1 ≤ i → i ≤ 5 → Forces i (K i) := by
  intro i hi hu
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact forces_sq 1
  · exact forces_2_4
  · exact forces_3_9
  · exact forces_4_15
  · exact forces_5_23

private theorem reject6 : Peso.Reject 5 6 29 22 248 f K := by
  unfold Peso.Reject
  decide +kernel

private theorem reject8 : Peso.Reject 5 8 29 20 248 f K := by
  unfold Peso.Reject
  decide +kernel

/-- El grado siete fuerza una terna independiente de vértices mínimos.
Uno de los dos lados de su vecindario pesa cero y tiene tres elementos. -/
private theorem low {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 29) (he : D.arcsIn U ≤ 124)
    (hmin : ∀ v ∈ U, 7 ≤ D.degIn U v)
    {v : V} (hv : v ∈ U) (hd : D.degIn U v = 7) :
    let L := U.filter fun x => D.degIn U x = 7
    let w := fun x => D.degIn U x - 7
    122 ≤ D.arcsIn U ∧ (∑ x ∈ D.nbIn U v, w x) ≤ 4 ∧ ¬ D.NoIndepIn L 3 := by
  let L := U.filter fun x => D.degIn U x = 7
  let w := fun x => D.degIn U x - 7
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  have hs : U.card = 1 + A.card + B.card + X.card := D.card_eq_of_mem hv
  have dv : A.card + B.card = 7 := (D.degIn_eq U v).symm.trans hd
  have den := extra77 D X ht (hn.nonIn hv) (by omega)
    (fun Y ny => ⟨mejora12 D Y ht ny,mejora14 D Y ht ny⟩)
  obtain ⟨ca,cb,eq⟩ := weight_cost D ht hn hmin hv
  change D.arcsIn X + 11*A.card + 2*X.card + B.card*7 + (∑ x ∈ B, w x) ≤
    D.arcsIn U + 60 at ca
  change D.arcsIn X + 11*B.card + 2*X.card + A.card*7 + (∑ x ∈ A, w x) ≤
    D.arcsIn U + 60 at cb
  change (∑ x ∈ D.nbIn U v, w x) = (∑ x ∈ A, w x) + (∑ x ∈ B, w x) at eq
  change 122 ≤ D.arcsIn U ∧ (∑ x ∈ D.nbIn U v, w x) ≤ 4 ∧ ¬ D.NoIndepIn L 3
  refine ⟨by omega,by omega,?_⟩
  intro no
  have large (S : Finset V) (su : S ⊆ U) (si : D.IsIndep S)
      (z : ∑ x ∈ S, w x = 0) : S.card < 3 := by
    refine no.card_lt ?_ si
    intro x hx
    have e : w x ≤ ∑ y ∈ S, w y := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hx
    have := hmin x (su hx)
    unfold w at e z
    exact mem_filter.mpr ⟨su hx,by omega⟩
  have inn := large B (D.inIn_subset U v) (isIndep_inIn ht _ _)
  have out := large A (D.outIn_subset U v) (isIndep_outIn ht _ _)
  omega

end Ciento

/-- Los vértices mínimos tienen grado entre seis y ocho. Para seis y
ocho basta la cota ponderada uniforme. Para siete se separan los lados. -/
theorem ciento25 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 29) : 125 ≤ D.arcsIn U := by
  by_contra! h
  have he : D.arcsIn U ≤ 124 := by omega
  have hex : ∃ t, ∃ v ∈ U, D.degIn U v = t := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨v,hv,hd⟩ := Nat.find_spec hex
  have hmin (x : V) (hx : x ∈ U) : D.degIn U v ≤ D.degIn U x :=
    hd.symm ▸ (Nat.find_min' hex ⟨x,hx,rfl⟩)
  have hk : D.degIn U v ≤ 8 := by
    have hsum := card_nsmul_le_sum U (fun x => D.degIn U x) (D.degIn U v) hmin
    rw [smul_eq_mul,hu] at hsum
    have tot : (∑ x ∈ U, D.degIn U x) = 2*D.arcsIn U := D.between_self U
    omega
  have h6 : 6 ≤ D.degIn U v := by
    obtain ⟨_,_,a,b⟩ := local_bounds ht hn forces_5_23 hv
    rw [D.degIn_eq]
    omega
  have d7 : D.degIn U v = 7 := by
    rcases (show D.degIn U v = 6 ∨ D.degIn U v = 7 ∨ D.degIn U v = 8 by omega) with k|k|k
    · exact (Peso.forbid D Ciento.reject6 Ciento.small Ciento.valid ht hn hu rfl v hv k
        (fun x hx => k ▸ hmin x hx) (by omega)).elim
    · exact k
    · exact (Peso.forbid D Ciento.reject8 Ciento.small Ciento.valid ht hn hu rfl v hv k
        (fun x hx => k ▸ hmin x hx) (by omega)).elim
  have low (x : V) (hx : x ∈ U) : 7 ≤ D.degIn U x := d7 ▸ hmin x hx
  let L := U.filter fun x => D.degIn U x = 7
  let H := U \ L
  let w := fun x => D.degIn U x - 7
  have lu : L ⊆ U := filter_subset _ _
  have sub : H ⊆ U := sdiff_subset
  have dis : Disjoint L H := disjoint_left.mpr fun _ hl hh => (mem_sdiff.mp hh).2 hl
  obtain ⟨sum,pos⟩ := weight_total D low
  change (∑ x ∈ H, w x) + U.card*7 = 2*D.arcsIn U at sum
  change ∀ x ∈ H, 1 ≤ w x at pos
  rw [hu] at sum
  obtain ⟨emin,_,tri⟩ := Ciento.low D ht hn hu he low hv d7
  change ¬ D.NoIndepIn L 3 at tri
  unfold NoIndepIn at tri
  push Not at tri
  obtain ⟨S,sl,s3,si⟩ := tri
  obtain ⟨Y,yh,y9,_,cost⟩ := weighted_bloc D (t:=4) ht hn (sl.trans lu) sub
    (disjoint_of_subset_left sl dis) si (by rw [s3]) forces_3_9 w pos
    (fun x hx => (Ciento.low D ht hn hu he low (lu (sl hx)) (mem_filter.mp (sl hx)).2).2.1)
  have upper (x : V) (hx : x ∈ Y) : w x ≤ 3 := by
    obtain ⟨a,b,_⟩ := local_bounds ht hn forces_5_23 (sub (yh hx))
    unfold w
    rw [D.degIn_eq]
    omega
  have hcap := sum_le_card_nsmul Y (fun x => w x) 3 upper
  rw [smul_eq_mul] at hcap
  omega

end K63.Puro
#print axioms K63.Puro.ciento25
