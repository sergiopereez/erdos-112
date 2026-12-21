import Ciento
import Promedio

/-!
En orden 42, los no vecinos de un vértice de grado once agotan
la suma de grados permitida. Esto deja como máximo dos excepciones
adyacentes a la regularidad.
-/
namespace K63.Puro
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)

namespace Rigidez

private def f4 (m : ℕ) := if m = 14 then 42 else if m = 13 then 33 else 0
private theorem v4 : Valid 4 f4 := by
  intro V D U ht hn
  unfold f4
  split_ifs with h14 h13
  · exact mejora14 D U ht hn h14
  · exact density13 D U ht hn h13
  · exact Nat.zero_le _

private def f5 (m : ℕ) :=
  if m = 22 then 88 else if m = 21 then 77 else if m = 20 then 67
  else if m = 19 then 56 else 0
private theorem v5 : Valid 5 f5 := by
  intro V D U ht hn
  unfold f5
  split_ifs with h22 h21 h20 h19
  · exact density22 D U ht hn h22
  · exact extra77 D U ht hn h21 (fun Y ny => ⟨mejora12 D Y ht ny, mejora14 D Y ht ny⟩)
  · exact extra20 D U ht hn h20
  · exact advance D forces_4_15 v4 (by decide : 0 < 19)
      (by unfold Test; decide +kernel) U ht hn h19
  · exact Nat.zero_le _

theorem k6 : Forces 6 32 :=
  ceiling forces_5_23 v5 (by decide) (by unfold Upper; decide +kernel)

theorem e30 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) : 138 ≤ D.arcsIn U :=
  advanceAvg D forces_5_23 v5 (by decide : 0 < 30) 26 1
    (by unfold CheckAvg; decide +kernel) U ht hn hu

theorem e31 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) : 152 ≤ D.arcsIn U :=
  advanceAvg D forces_5_23 v5 (by decide : 0 < 31) 24 1
    (by unfold CheckAvg; decide +kernel) U ht hn hu

private theorem top {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (v : V) (hv : v ∈ U) : D.degIn U v ≤ 12 := by
  obtain ⟨a,b,_⟩ := local_bounds ht hn k6 hv
  rw [D.degIn_eq]
  omega

/-- El grado diez es inviable. En grado once hay treinta no vecinos,
todos de grado doce, y el núcleo tiene exactamente 138 arcos. -/
theorem local42 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 42) (v : V) (hv : v ∈ U) :
    11 ≤ D.degIn U v ∧ (D.degIn U v = 11 →
      D.arcsIn (D.nonIn U v) = 138 ∧ ∀ x ∈ D.nonIn U v, D.degIn U x = 12) := by
  let A := D.outIn U v
  let B := D.inIn U v
  let X := D.nonIn U v
  obtain ⟨ha,hb,hx,hs⟩ := local_bounds ht hn k6 hv
  change X.card < 32 at hx
  change U.card = 1+A.card+B.card+X.card at hs
  have dv : D.degIn U v = A.card + B.card := D.degIn_eq U v
  have nx : D.NoIndepIn X 6 := hn.nonIn hv
  have cut (S : Finset V) (su : S ⊆ U) (si : D.IsIndep S) (sd : Disjoint S X) :
      2*X.card + 12*S.card ≤ D.between S X + 84 := by
    have bound := hn.card_lt su si
    have h := Direct.wide_cut D (r:=6-S.card) ht si sd
      (hn.mono (union_subset su (D.nonIn_subset U v))) nx (by omega)
    omega
  have a := cut A (D.outIn_subset U v) (isIndep_outIn ht _ _) (D.disjoint_outIn_nonIn U v)
  have b := cut B (D.inIn_subset U v) (isIndep_inIn ht _ _) (D.disjoint_inIn_nonIn U v)
  have low : 2*D.arcsIn X + 4*X.card + 12*D.degIn U v ≤
      (∑ x ∈ X, D.degIn U x) + 168 := by
    have eq : (∑ x ∈ X, D.degIn U x) = D.between A X + D.between B X +
        D.between X X := D.sum_degIn_nonIn U v
    rw [D.between_self] at eq
    omega
  have cap (x : V) (h : x ∈ X) : D.degIn U x ≤ 12 :=
    top D ht hn x (D.nonIn_subset U v h)
  have high := sum_le_card_nsmul X (fun x => D.degIn U x) 12 cap
  rw [smul_eq_mul] at high
  constructor
  · by_contra! h
    have h31 := e31 D X ht nx (by omega)
    omega
  intro hd
  have h30 := e30 D X ht nx (by omega)
  change D.arcsIn X = 138 ∧ ∀ x ∈ X, D.degIn U x = 12
  refine ⟨by omega,(sum_eq_sum_iff_of_le cap).mp ?_⟩
  rw [sum_const,smul_eq_mul]
  omega

end Rigidez

/-- La alternativa no regular consta de una sola arista entre los
dos vértices de grado once. Todos los demás tienen grado doce. -/
theorem rigidez42 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 42) :
    (D.arcsIn U = 252 ∧ ∀ x ∈ U, D.degIn U x = 12) ∨
    (D.arcsIn U = 251 ∧ ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ D.Adj x y ∧
      D.degIn U x = 11 ∧ D.degIn U y = 11 ∧
      ∀ z ∈ U, z ≠ x → z ≠ y → D.degIn U z = 12) := by
  let L := U.filter fun x => D.degIn U x = 11
  have lu : L ⊆ U := filter_subset _ _
  have low := Rigidez.local42 D ht hn hu
  have high := Rigidez.top D ht hn
  have eq (x : V) (hx : x ∈ L) : D.degIn U x = 11 := (mem_filter.mp hx).2
  have reg (x : V) (hx : x ∈ U) (nx : x ∉ L) : D.degIn U x = 12 := by
    have := (low x hx).1
    have := high x hx
    have neq : D.degIn U x ≠ 11 := fun h => nx (mem_filter.mpr ⟨hx,h⟩)
    omega
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (ne : x ≠ y) : D.Adj x y := by
    by_contra n
    have mem : x ∈ D.nonIn U y := mem_nonIn.mpr ⟨lu hx,ne,n⟩
    have := ((low y (lu hy)).2 (eq y hy)).2 x mem
    have := eq x hx
    omega
  have no : D.NoIndepIn L 2 := by
    intro W sub h2 i
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < W.card by omega)
    exact (clique x (sub hx) y (sub hy) ne).elim (i x hx y hy) (i y hy x hx)
  have small := no.card_lt_of_forces ht forces_2_4
  have hand : 2*D.arcsIn U + L.card = 504 := by
    have deg (x : V) (hx : x ∈ U) :
        D.degIn U x + (if D.degIn U x = 11 then 1 else 0) = 12 := by
      have := (low x hx).1
      have := high x hx
      split_ifs <;> omega
    have count := sum_congr rfl deg
    rw [sum_add_distrib,←card_filter,sum_const,smul_eq_mul,hu] at count
    change D.between U U + L.card = 42*12 at count
    rw [D.between_self] at count
    exact count
  by_cases nil : L.card = 0
  · left
    refine ⟨by omega,fun x hx => reg x hx ?_⟩
    rw [card_eq_zero.mp nil]
    exact notMem_empty x
  obtain ⟨x,y,ne,leq⟩ := card_eq_two.mp (show L.card = 2 by omega)
  have hx : x ∈ L := by rw [leq]; simp
  have hy : y ∈ L := by rw [leq]; simp
  right
  refine ⟨by omega,x,lu hx,y,lu hy,ne,clique x hx y hy ne,eq x hx,eq y hy,?_⟩
  intro z hz zx zy
  exact reg z hz (by rw [leq,mem_insert,mem_singleton]; exact fun h => h.elim zx zy)

theorem e42 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 42) : 251 ≤ D.arcsIn U := by
  rcases rigidez42 D U ht hn hu with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
end K63.Puro

#print axioms K63.Puro.rigidez42
#print axioms K63.Puro.e42
