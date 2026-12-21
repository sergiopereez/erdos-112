import NoSeis
import Pares

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

/-- Para cada vértice z que no toca B, hay a lo sumo dos privados de cada b
que tampoco tocan z. Contamos además una vez los demás vértices sin contacto
y dos veces el propio z. -/
theorem apoyo {B X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep B)
    (hd : Disjoint B X) (hn : D.NoIndepIn (B ∪ X) 6)
    (hb : B.card = 4) (hx : X.card = 21)
    (z : V) (hz : z ∈ blancos D B X) :
    33 ≤ D.between B X + (blancos D B X).card + D.degIn X z ∧
    (D.between B X + (blancos D B X).card + D.degIn X z = 33 →
      ∀ x ∈ X, D.degIn B x ≤ 2 ∧ (D.degIn B x = 2 → ¬ D.Adj x z)) := by
  let Z := blancos D B X
  have zx : z ∈ X := (mem_filter.mp hz).1
  have nz : D.NoIndepIn Z 2 := libreZ D hi hd hn (r:=1) (by omega)
  let f (x : V) := if D.Adj x z then 0 else 1
  have bound (b : V) (h : b ∈ B) :
      (∑ x ∈ privados D B X b, f x) ≤ 2 := by
    let P := privados D B X b
    let Q := P.filter fun x => ¬ D.Adj x z
    have hpz : D.NoIndepIn (P ∪ Z) 3 := librePZ D hi hd hn (r:=1) (by omega) b h
    have hq : D.NoIndepIn Q 2 := by
      apply (hpz.nonIn (mem_union_right _ hz)).mono
      intro x hh
      obtain ⟨px,nax⟩ := mem_filter.mp hh
      have ne : x ≠ z := by
        intro e
        have h1 : D.degIn B x = 1 := (mem_filter.mp px).2.1
        have h0 : D.degIn B z = 0 := (mem_filter.mp hz).2
        rw [e] at h1
        omega
      exact mem_nonIn.mpr ⟨mem_union_left _ px,ne,nax⟩
    have a := hq.card_lt (D.outIn_subset Q b) (isIndep_outIn ht Q b)
    have c := hq.card_lt (D.inIn_subset Q b) (isIndep_inIn ht Q b)
    have eq : Q.card = D.degIn Q b := by
      unfold degIn nbIn
      rw [filter_true_of_mem]
      intro x hx'
      exact (D.adj_comm _ _).mp (mem_filter.mp (mem_filter.mp hx').1).2.2
    have ef : (∑ x ∈ privados D B X b, f x) = Q.card := by
      unfold Q P
      rw [card_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold f
      split_ifs <;> tauto
    rw [ef,eq,D.degIn_eq]
    omega
  have upper := sum_le_card_nsmul B (fun b => ∑ x ∈ privados D B X b, f x) 2 bound
  rw [hb,smul_eq_mul,sum_priv] at upper
  let cost (x : V) := D.degIn B x + (if D.degIn B x = 0 then 1 else 0) +
    (if x = z then 1 else 0) + (if D.Adj x z then 1 else 0) +
    (if D.degIn B x = 1 then f x else 0)
  have lower (x : V) (hx' : x ∈ X) : 2 ≤ cost x := by
    have sep (h0 : D.degIn B x = 0) (ne : x ≠ z) : D.Adj x z := by
      by_contra bad
      have xm : x ∈ Z := mem_filter.mpr ⟨hx',h0⟩
      have q := (nz.nonIn hz).card_lt (singleton_subset_iff.mpr (mem_nonIn.mpr ⟨xm,ne,bad⟩))
        (by intro a ha b hb'; simp only [mem_singleton] at ha hb'; rw [ha,hb']; exact D.irrefl x)
      rw [card_singleton] at q
      omega
    unfold cost f
    by_cases h : D.degIn B x = 0
    · by_cases eq : x = z
      · simp [eq]; split_ifs <;> omega
      · simp [h,sep h eq]
    · split_ifs <;> omega
  have total := sum_le_sum lower
  have val : (∑ x ∈ X, cost x) = D.between B X + (blancos D B X).card + 1 +
      D.degIn X z + (∑ x ∈ X, if D.degIn B x = 1 then f x else 0) := by
    unfold cost
    have ez : (X.filter (fun x => x = z)).card = 1 := by rw [filter_eq' X z]; simp [zx]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      ← card_filter,← card_filter,← card_filter,ez]
    rfl
  have loweq : (∑ _x ∈ X, (2:ℕ)) = 42 := by rw [sum_const,smul_eq_mul,hx]
  refine ⟨by omega,?_⟩
  intro eq x hx'
  have ex := (sum_eq_sum_iff_of_le lower).mp (by omega) x hx'
  unfold cost at ex
  by_cases h : D.Adj x z
  · rw [ite_eq_left h] at ex
    omega
  · exact ⟨by omega,fun _ => h⟩

namespace Lado
variable {D} {U A B : Finset V} {v : V} (P : Lado D U v A B)
include P

theorem blancos31 (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (hv : v ∈ bajos D U) :
    let X := D.nonIn U v
    let Z := blancos D B X
    1 ≤ Z.card ∧ Z.card ≤ 3 ∧ 25 ≤ D.between B X + Z.card ∧
    (D.between B X = 22 →
      Z.card = 3 ∧ (∀ z ∈ Z, D.degIn X z = 8) ∧
        ∀ x ∈ X, D.degIn B x ≤ 2 ∧
          (D.degIn B x = 2 → ∀ z ∈ Z, ¬ D.Adj x z)) := by
  let X := D.nonIn U v
  let Z := blancos D B X
  have vu : v ∈ U := (mem_filter.mp hv).1
  have dv : D.degIn U v = 9 := (mem_filter.mp hv).2
  have cx : X.card = 21 := by unfold X; have := unionDegree D U vu; omega
  have cb := P.cb
  have cut : D.between B X ≤ 24 := by
    have h := P.cuentaBaja ht hn hu hv
    dsimp only at h
    unfold X
    omega
  have n : D.NoIndepIn (B ∪ X) 6 := hn.mono (union_subset P.bu (D.nonIn_subset U v))
  have nz : D.NoIndepIn Z 2 := libreZ D P.ib P.db n (r:=1) (by omega)
  have cz : Z.card ≤ 3 := by have := nz.card_lt_of_forces ht forces_2_4; omega
  have exist : Z.Nonempty := by
    by_contra bad
    have all (x : V) (hx : x ∈ X) : 1 ≤ D.degIn B x := by
      by_contra! h
      exact bad ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    have h := private_cut D ht P.ib P.db (by rw [cb]; exact n) all
    change 2*X.card ≤ D.between B X + 4*B.card at h
    omega
  have top (z : V) : D.degIn X z ≤ 8 := by
    have nx : D.NoIndepIn X 5 := hn.nonIn vu
    have a := nx.card_lt (D.outIn_subset X z) (isIndep_outIn ht _ _)
    have b := nx.card_lt (D.inIn_subset X z) (isIndep_inIn ht _ _)
    rw [D.degIn_eq]
    omega
  have h (z : V) (hz : z ∈ Z) : 33 ≤ D.between B X + Z.card + D.degIn X z :=
    (apoyo D ht P.ib P.db n cb cx z hz).1
  obtain ⟨z,hz⟩ := exist
  have low := h z hz
  have hi := top z
  change 1 ≤ Z.card ∧ Z.card ≤ 3 ∧ 25 ≤ D.between B X + Z.card ∧
    (D.between B X = 22 →
      Z.card = 3 ∧ (∀ z ∈ Z, D.degIn X z = 8) ∧
        ∀ x ∈ X, D.degIn B x ≤ 2 ∧
          (D.degIn B x = 2 → ∀ z ∈ Z, ¬ D.Adj x z))
  refine ⟨by omega,cz,by omega,?_⟩
  intro eq
  have tight (w : V) (hw : w ∈ Z) : D.between B X + Z.card + D.degIn X w = 33 := by
    have := h w hw
    have := top w
    omega
  refine ⟨by omega,fun w hw => ?_,fun x hx => ?_⟩
  · have := tight w hw
    omega
  · have q (w : V) (hw : w ∈ Z) :=
      (apoyo D ht P.ib P.db n cb cx w hw).2 (tight w hw) x hx
    exact ⟨(q z hz).1,fun e w hw => (q w hw).2 e⟩
end Lado
end K63.Puro.Red31

#print axioms K63.Puro.Red31.Lado.blancos31
