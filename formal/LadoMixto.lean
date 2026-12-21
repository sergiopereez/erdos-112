import Afinar30

/-!
Cada semivecindario produce una pareja de funciones. La primera cuenta
vecinos comunes y la segunda, caminos de longitud dos. El mismo argumento
se aplica en las dos orientaciones.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

private theorem suma5M {S U : Finset V} (su : S ⊆ U)
    (R : V → V → Prop) (h : ∀ z ∈ S, (U.filter fun w => R w z).card ≤ 5) :
    (∑ w ∈ U, ((S ∩ U.filter (R w)).card:ℤ)) ≤ 5*(S.card:ℤ) := by
  have c (W : Finset V) : (W.card : ℤ) = ∑ _x ∈ W, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  have e (w : V) : S ∩ U.filter (R w) = S.filter (R w) := by
    ext z
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,su h.1,h.2⟩⟩
  have d (z : V) (hz : z ∈ S) : (∑ w ∈ U, if R w z then (1:ℤ) else 0) ≤ 5 := by
    rw [← sum_filter,← c]
    exact_mod_cast h z hz
  have le := sum_le_sum d
  rw [sum_const,nsmul_eq_mul,mul_comm] at le
  simp only [e,c,sum_filter]
  rw [sum_comm]
  rw [← c]
  exact le

structure Terminos (D : OGraph V) (U : Finset V) (v : V)
    (S : Finset V) (i k : V → ℤ) : Prop where
  su : S ⊆ U
  si : D.IsIndep S
  sd : Disjoint S (D.nonIn U v)
  nn : ∀ w : V, 0 ≤ i w ∧ 0 ≤ k w
  eq : ∀ w : V, i w + k w = D.degIn S w
  sum : (∑ w ∈ U, i w) ≤ 5*(S.card:ℤ)
  diag : i v = S.card
  z : k v = 0
  n : ∀ w ∈ D.nbIn U v, i w = 0
  priv : ∀ s ∈ S, D.IsIndep ((privados D S (D.nonIn U v) s).filter fun w => i w = 0)

private theorem camino0M (U : Finset V) (v : V) : camino D U v v = 0 := by
  have d : Disjoint (D.outIn U v) (D.inIn U v) :=
    disjoint_left.mpr fun _ h g => D.asymm _ _ (mem_outIn.mp h).2 (mem_inIn.mp g).2
  rw [camino,Finset.disjoint_iff_inter_eq_empty.mp d,card_empty]
  rfl

theorem salidaM {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6) (v : V) :
    Terminos D U v (D.outIn U v) (sal D U v) (camino D U v) := by
  have su := D.outIn_subset U v
  exact ⟨su,isIndep_outIn ht U v,D.disjoint_outIn_nonIn U v,
    fun _ => by unfold sal camino; omega,
    deg_subset D su,suma5M su D.arc (fun z hz => (local_bounds ht hn forces_5_23 (su hz)).2.1),
    by simp [sal],camino0M D U v,fun _ hw => (ady D ht hw).1,
    indSal D ht v (D.nonIn_subset U v)⟩

theorem entradaM {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6) (v : V) :
    Terminos D U v (D.inIn U v) (ent D U v) (fun w => camino D U w v) := by
  have su := D.inIn_subset U v
  have eq (w : V) : ent D U v w + camino D U w v = D.degIn (D.inIn U v) w := by
    unfold ent camino
    rw [add_comm,inter_comm (D.outIn U w)]
    exact deg_subset D su w
  exact ⟨su,isIndep_inIn ht U v,D.disjoint_inIn_nonIn U v,
    fun _ => by unfold ent camino; omega,eq,
    suma5M su (fun w z => D.arc z w) (fun z hz => (local_bounds ht hn forces_5_23 (su hz)).1),
    by simp [ent],camino0M D U v,fun _ hw => (ady D ht hw).2.1,
    indEnt D ht v (D.nonIn_subset U v)⟩

namespace Terminos
variable {D} {U S : Finset V} {v : V} {i k : V → ℤ} (P : Terminos D U v S i k)
include P

theorem suma (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6) :
    (∑ w ∈ U, i w) + (∑ w ∈ U, k w) + (gasto D U S:ℤ) = 10*(S.card:ℤ) := by
  have s := gastoEq D ht hn S P.su
  change D.between U S + _ = _ at s
  rw [symm] at s
  rw [← sum_add_distrib,sum_congr rfl (fun w _ => P.eq w),← castSumaM]
  change (D.between S U:ℤ) + (gasto D U S:ℤ) = _
  omega

theorem sumaN (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6) (hv : v ∈ U) :
    (∑ w ∈ D.nbIn U v, k w) + (gasto D U S:ℤ) + (D.between S (D.nonIn U v):ℤ) =
      9*(S.card:ℤ) := by
  have t := P.suma ht hn
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  rw [parte D U hv i,parte D U hv k,P.diag,P.z,n0] at t
  have p := sum_congr (s₁:=D.nonIn U v) rfl (fun w _ => P.eq w)
  rw [sum_add_distrib,← castSumaM] at p
  change _ = (D.between S (D.nonIn U v):ℤ) at p
  omega

theorem sumaX (hv : v ∈ U) :
    (∑ w ∈ D.nonIn U v, i w) ≤ 4*(S.card:ℤ) := by
  have s := P.sum
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  rw [parte D U hv i,P.diag,n0] at s
  omega

theorem cuatroX (hv : v ∈ U) (hs : S.card = 4) :
    let X := D.nonIn U v
    (∑ w ∈ X, ((i w)^2 - (k w)^2)) + (D.between S X:ℤ) ≤ 4*(∑ w ∈ U, i w) := by
  have point (w : V) (_ : w ∈ D.nonIn U v) :
      (i w)^2 - (k w)^2 + (D.degIn S w:ℤ) ≤ 5*i w := by
    have e := P.eq w
    have n := P.nn w
    have size : D.degIn S w ≤ S.card := card_le_card (filter_subset _ _)
    have h : i w ≤ 4 := by omega
    have lo : k w ≤ (k w)^2 := by
      by_cases z : k w = 0
      · rw [z]; decide
      · nlinarith only [mul_nonneg n.2 (show 0 ≤ k w - 1 by omega)]
    nlinarith only [mul_le_mul_of_nonneg_right h n.1,lo,e]
  have sum := sum_le_sum point
  rw [sum_add_distrib,← castSumaM,zfactorM] at sum
  have := P.sumaX hv
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  dsimp only [between]
  rw [parte D U hv i,P.diag,n0]
  omega

end Terminos

theorem seisContactos {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) {v : V} (hv : v ∈ U) (w : V) (hw : w ∈ D.nonIn U v) :
    sal D U v w + camino D U v w + ent D U v w + camino D U w v ≤ 6 := by
  obtain ⟨wu,_,e⟩ := mem_nonIn.mp hw
  have dv := tope10 D ht hn hv
  have dw := tope10 D ht hn wu
  have := unionDegree D U hv
  obtain ⟨_,_,_,_⟩ := local_bounds ht (hn.nonIn hv) forces_4_15 hw
  have := D.degIn_eq (D.nonIn U v) w
  have := D.degIn_split U (show ¬ D.Adj v w from fun h => e ((D.adj_comm w v).mpr h))
  have := (salidaM D ht hn v).eq w
  have := (entradaM D ht hn v).eq w
  omega

theorem Terminos.ajuste {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hv : v ∈ U) (hs : S.card = 5)
    (j : V → ℤ) (op : ∀ w ∈ D.nonIn U v, i w + k w + j w ≤ 6) :
    let X := D.nonIn U v
    2*(∑ w ∈ X, ((i w)^2 - (k w)^2)) ≤
      2*(4*(∑ w ∈ U, i w) + (D.between S X:ℤ) + 10 - 6*(X.card:ℤ)) +
      (∑ w ∈ U, (i w - j w)^2) := by
  have q := cincoAfinado D ht P.si P.sd (hn.mono (union_subset P.su (D.nonIn_subset U v)))
      hs i k j op (fun w _ => P.nn w) (fun w _ => P.eq w) P.priv
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  have le : (∑ w ∈ D.nonIn U v, (i w - j w)^2) ≤ (∑ w ∈ U, (i w - j w)^2) :=
    sum_le_sum_of_subset_of_nonneg (D.nonIn_subset U v) (fun _ _ _ => sq_nonneg _)
  dsimp only
  rw [parte D U hv i,P.diag,n0]
  omega

private theorem cuadraticaM (t b : ℤ) : (2*b+1)*t - b*(b+1) ≤ t^2 := by
  by_cases h : t ≤ b
  · nlinarith only [mul_nonneg (show 0 ≤ b-t by omega) (show 0 ≤ b+1-t by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ t-b by omega) (show 0 ≤ t-b-1 by omega)]

theorem filasN {U : Finset V} (ht : ¬ D.HasTT) {v : V} (b : ℤ) :
    (∑ w ∈ D.nbIn U v, saldo D U v w) ≤
      (D.degIn U v:ℤ)*(b*(b+1)) - (2*b+1)*((∑ w ∈ D.nbIn U v, camino D U v w) +
        (∑ w ∈ D.nbIn U v, camino D U w v)) := by
  have point (w : V) (hw : w ∈ D.nbIn U v) :
      saldo D U v w ≤ b*(b+1) - (2*b+1)*(camino D U v w + camino D U w v) := by
    obtain ⟨i,j,h⟩ := ady D ht hw
    have q := cuadraticaM (camino D U v w + camino D U w v) b
    rw [saldo,i,j]
    rcases h with h|h <;> rw [h] at q ⊢ <;> norm_num at q ⊢ <;> omega
  have bound := sum_le_sum point
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,zfactorM,sum_add_distrib] at bound
  exact bound

end K63.Puro.Red31

#print axioms K63.Puro.Red31.Terminos.ajuste
