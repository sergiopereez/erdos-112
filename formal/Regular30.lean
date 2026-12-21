import Filas30

/-!
En orden 30, el núcleo de algún vértice de un grafo diez-regular libre
de TT y de conjuntos independientes de tamaño seis tiene a lo sumo 65 arcos.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

theorem corte30 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U) :
    let X := D.nonIn U v
    X.card = 19 ∧ D.between (D.outIn U v) X + D.arcsIn X = 95 ∧
                  D.between (D.inIn U v) X + D.arcsIn X = 95 := by
  have sm (S : Finset V) (su : S ⊆ U) : (∑ x ∈ S, D.degIn U x) = S.card * 10 := by
    rw [sum_congr rfl (fun x hx => reg x (su hx)),sum_const,smul_eq_mul]
  have e := sm U (Subset.refl _)
  change D.between U U = U.card * 10 at e
  rw [D.between_self,hu] at e
  obtain ⟨eq1,eq2⟩ := cost D hv ht
  rw [sm _ (D.inIn_subset U v)] at eq1
  rw [sm _ (D.outIn_subset U v)] at eq2
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  have d := reg v hv
  rw [D.degIn_eq] at d
  exact ⟨by omega,by omega,by omega⟩

private theorem zfactor30 (U : Finset V) (f : V → ℤ) (a : ℤ) :
    (∑ x ∈ U, a*f x) = a * ∑ x ∈ U, f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, mul_add,ih]

private theorem cuadratica (t : ℤ) : 7*t - 12 ≤ t^2 := by
  by_cases h : t ≤ 3
  · nlinarith only [mul_nonneg (show 0 ≤ 3-t by omega) (show 0 ≤ 4-t by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ t-4 by omega)]

theorem vecinos30 {U : Finset V} (ht : ¬ D.HasTT) {v : V}
    (deg : D.degIn U v = 10) :
    (∑ w ∈ D.nbIn U v, saldo D U v w) ≤
      120 - 7*((∑ w ∈ D.nbIn U v, camino D U v w) + (∑ w ∈ D.nbIn U v, camino D U w v)) := by
  have point (w : V) (hw : w ∈ D.nbIn U v) :
      saldo D U v w ≤ 12 - 7*(camino D U v w + camino D U w v) := by
    obtain ⟨i,j,h⟩ := ady D ht hw
    have q := cuadratica (camino D U v w + camino D U w v)
    unfold saldo
    rw [i,j]
    rcases h with h|h <;> rw [h] at q ⊢ <;> norm_num at q ⊢ <;> omega
  unfold degIn at deg
  have bound := sum_le_sum point
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,deg,zfactor30,sum_add_distrib] at bound
  exact bound

/-- El saldo de una fila con núcleo de al menos 66 arcos es como máximo −4. -/
theorem regularFila30 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U)
    (sat : 66 ≤ D.arcsIn (D.nonIn U v)) :
    (∑ w ∈ U, saldo D U v w) + 16*(D.arcsIn (D.nonIn U v) : ℤ) ≤ 1052 := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
    omega
  obtain ⟨a,b⟩ := r v hv
  obtain ⟨i,j,z⟩ := diagonal D U v a b
  obtain ⟨ia,ja,ka,la⟩ := suma25 D r hv
  have inz : (∑ w ∈ D.nbIn U v, sal D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).1
  have jnz : (∑ w ∈ D.nbIn U v, ent D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).2.1
  rw [parte D U hv,i,inz] at ia
  rw [parte D U hv,j,jnz] at ja
  rw [parte D U hv,z] at ka la
  obtain ⟨hx,ca,cb⟩ := corte30 D U ht hn hu reg hv
  have xu := D.nonIn_subset U v
  have sa := D.outIn_subset U v
  have sb := D.inIn_subset U v
  obtain ⟨kx,x1⟩ := cuadrado30 D ht (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v)
    (hn.mono (union_subset sa xu)) a hx (by omega) (sal D U v) (camino D U v)
    (fun _ _ => by unfold sal camino; omega)
    (fun w _ => deg_subset D sa w) (by omega) (indSal D ht v xu)
  have eql (w : V) (_ : w ∈ D.nonIn U v) :
      ent D U v w + camino D U w v = D.degIn (D.inIn U v) w := by
    unfold ent camino
    rw [add_comm,inter_comm (D.outIn U w)]
    exact deg_subset D sb w
  obtain ⟨lx,x2⟩ := cuadrado30 D ht (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v)
    (hn.mono (union_subset sb xu)) b hx (by omega) (ent D U v) (fun w => camino D U w v)
    (fun _ _ => by unfold ent camino; omega)
    eql (by omega) (indEnt D ht v xu)
  have x3 : (∑ w ∈ D.nonIn U v, saldo D U v w) +
      2*(D.arcsIn (D.nonIn U v) : ℤ) ≤ 182 := by
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at x1 x2 ⊢
    omega
  have n := vecinos30 D ht (reg v hv)
  have d : saldo D U v v = 50 := by unfold saldo; rw [i,j,z]; rfl
  rw [parte D U hv,d]
  omega

/-- Algún núcleo de orden 19 tiene como máximo 65 arcos. -/
theorem regular30 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) :
    ∃ v ∈ U, D.arcsIn (D.nonIn U v) ≤ 65 := by
  by_contra! h
  have f (v : V) (hv : v ∈ U) : (∑ w ∈ U, saldo D U v w) ≤ -4 := by
    have q := regularFila30 D U ht hn hu reg hv (h v hv)
    have := h v hv
    omega
  have tot := sum_le_sum f
  rw [← cuarto D U,sum_const,nsmul_eq_mul,hu] at tot
  have nn : 0 ≤ ∑ v ∈ U, ∑ w ∈ U, (sal D U v w - ent D U v w)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  omega

end K63.Puro.Red31

#print axioms K63.Puro.Red31.regular30
