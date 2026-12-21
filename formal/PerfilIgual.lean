import Regla

/-!
Inicio formal de la rama de igualdad simultánea. Se usa la estimación
de balanceCorto, conservando las holguras de cada pareja. Se reproducen
los dos auxiliares privados de ParejaRaiz que cuentan marcas y contactos.
No se presupone que los nueve perfiles sean imposibles simultáneamente.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 4500000

def marcaIgual (i k : ℤ) : ℤ := if i=0 ∧ k=1 then 1 else 0

def restoIgual (i j k l : ℤ) : ℤ :=
  (3*(i+j) - (k+l) - 4 + 2*(marcaIgual i k + marcaIgual j l)) -
    (i^2 + j^2 - k^2 - l^2 - (i-j)^2)

/-- Las tres alternativas contienen cuatro, cuatro y un perfil, respectivamente. -/
def NuevePerfiles (i j k l : ℤ) : Prop :=
  (i=0 ∧ j=0 ∧ (k=1 ∨ k=2) ∧ (l=1 ∨ l=2)) ∨
  (i=1 ∧ j=1 ∧ (k=0 ∨ k=1) ∧ (l=0 ∨ l=1)) ∨
  (i=2 ∧ j=2 ∧ k=0 ∧ l=0)

private theorem restoNN (i j k l : ℤ) (a : 0 ≤ i) (b : 0 ≤ j) (c : 0 ≤ k) (d : 0 ≤ l)
    (e : 1 ≤ i+k) (f : 1 ≤ j+l) (g : i+j+k+l ≤ 4) :
    0 ≤ restoIgual i j k l := by
  have ric : i ≤ 3 := by omega
  have rjc : j ≤ 3 := by omega
  have rkc : k ≤ 3 := by omega
  have rlc : l ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals interval_cases l <;> first | omega | decide

private theorem clasificarIgual (i j k l : ℤ) (a : 0 ≤ i) (b : 0 ≤ j)
    (c : 0 ≤ k) (d : 0 ≤ l) (e : 1 ≤ i+k) (f : 1 ≤ j+l)
    (u : 1 ≤ i+l) (t : 1 ≤ j+k) (g : i+j+k+l ≤ 4) :
    restoIgual i j k l = 0 → restoIgual i j l k = 0 → NuevePerfiles i j k l := by
  have ric : i ≤ 3 := by omega
  have rjc : j ≤ 3 := by omega
  have rkc : k ≤ 3 := by omega
  have rlc : l ≤ 3 := by omega
  unfold NuevePerfiles
  interval_cases i <;> interval_cases j <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals interval_cases l <;> first | omega | decide

private theorem marcaAux {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (hn : D.NoIndepIn U 6) (hs : S.card = 5) :
    (∑ w ∈ D.nonIn U v, marcaIgual (i w) (k w)) ≤ 5 ∧
    (∀ w ∈ D.nonIn U v, 1 ≤ i w + k w) := by
  let X := D.nonIn U v
  have hn := hn.mono (union_subset P.su (D.nonIn_subset U v))
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn S w = 1 then f w else 0
  have cap (s : V) (h : s ∈ S) : (∑ w ∈ privados D S X s, f w) ≤ 1 := by
    have no := librePZ D P.si P.sd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (P.priv s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul S (fun s => ∑ w ∈ privados D S X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 5 := by
    rw [← castSumaM]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 5 from h)
  constructor
  · have eq (w : V) (_ : w ∈ X) : marcaIgual (i w) (k w) = (g w : ℤ) := by
      have := P.eq w
      dsimp [marcaIgual,g,f]
      split_ifs <;> omega
    exact (sum_congr rfl eq).trans_le bound
  · intro w hw
    have pos : 1 ≤ D.degIn S w := by
      by_contra! h
      have ind : D.IsIndep (insert w S) := by
        apply isIndep_insert P.si
        intro a ha aw
        have u : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
        exact (not_lt.mpr (card_pos.mpr ⟨a,u⟩)) h
      have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
      rw [card_insert_of_notMem (disjoint_right.mp P.sd hw), hs] at size
      omega
    rw [P.eq w]
    omega

private theorem cuentaAux {D : OGraph V} {U S : Finset V} {v : V} {i k : V → ℤ}
    (P : Terminos D U v S i k) (hv : v ∈ U) (hs : S.card = 5)
    (s : (∑ w ∈ U, i w) = 25) :
    (∑ w ∈ D.nonIn U v, i w) = 20 ∧
    (∑ w ∈ D.nonIn U v, k w) + 20 = (D.between S (D.nonIn U v) : ℤ) := by
  have both := sum_congr (s₁:=D.nonIn U v) rfl (fun w _ => P.eq w)
  rw [sum_add_distrib,← castSumaM] at both
  have n0 : (∑ w ∈ D.nbIn U v, i w) = 0 := sum_eq_zero P.n
  rw [parte D U hv i,P.diag,n0,hs] at s
  change _ + _ = (D.between S (D.nonIn U v) : ℤ) at both
  omega

/-- En cada fila se agotan las cinco marcas de cada lado y cada pareja
de no adyacentes alcanza la igualdad en la estimación puntual. -/
theorem marcasIgualdad (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (h : Igualdad D U) {v : V} (hv : v ∈ U) :
    (∑ w ∈ D.nonIn U v, marcaIgual (sal D U v w) (camino D U v w)) = 5 ∧
    (∑ w ∈ D.nonIn U v, marcaIgual (ent D U v w) (camino D U w v)) = 5 ∧
    (∀ w ∈ D.nonIn U v, 1 ≤ sal D U v w + camino D U v w ∧
      1 ≤ ent D U v w + camino D U w v ∧
      restoIgual (sal D U v w) (ent D U v w) (camino D U v w) (camino D U w v) = 0) := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 5 ∧ (D.inIn U x).card = 5 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hx
    omega
  obtain ⟨a,b⟩ := r v hv
  obtain ⟨i,j,z⟩ := diagonal D U v a b
  obtain ⟨ia,ja,ka,la⟩ := suma25 D r hv
  obtain ⟨hx,ca,cb⟩ := corte30 D U ht hn hu reg hv
  have P := salidaM D ht hn v
  have Q := entradaM D ht hn v
  obtain ⟨g1,pos1⟩ := marcaAux P hn a
  obtain ⟨g2,pos2⟩ := marcaAux Q hn b
  obtain ⟨i1,k1⟩ := cuentaAux P hv a ia
  obtain ⟨j1,l1⟩ := cuentaAux Q hv b ja
  let R (w : V) := restoIgual (sal D U v w) (ent D U v w) (camino D U v w) (camino D U w v)
  have nn (w : V) (hw : w ∈ D.nonIn U v) : 0 ≤ R w :=
    restoNN _ _ _ _ (P.nn w).1 (Q.nn w).1 (P.nn w).2 (Q.nn w).2
      (pos1 w hw) (pos2 w hw) (techoComun D hv hu reg c ht hn hw)
  have sumNN := sum_nonneg nn
  have h4 : (∑ w ∈ D.nonIn U v, (sal D U v w - ent D U v w)^2) ≤
      (∑ w ∈ U, (sal D U v w - ent D U v w)^2) :=
    sum_le_sum_of_subset_of_nonneg (D.nonIn_subset U v) (fun _ _ _ => sq_nonneg _)
  have n := vecinosExactos D (U:=U) ht v
  rw [reg v hv] at n
  norm_num at n
  rw [parte D U hv,z] at ka la
  have di : saldo D U v v = 50 := by unfold saldo; rw [i,j,z]; rfl
  obtain ⟨eq,e,disp⟩ := h v hv
  rw [cuentaFila,parte D U hv (saldo D U v),di] at eq
  have rel : (∑ w ∈ D.nonIn U v, R w) ≤
      2*((∑ w ∈ D.nonIn U v, marcaIgual (sal D U v w) (camino D U v w)) +
      (∑ w ∈ D.nonIn U v, marcaIgual (ent D U v w) (camino D U w v))) - 20 := by
    simp only [R,restoIgual,saldo,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      zfactorM] at n eq ⊢
    omega
  have zero : ∑ w ∈ D.nonIn U v, R w = 0 := by omega
  exact ⟨by omega,by omega,fun w hw =>
    ⟨pos1 w hw,pos2 w hw,(sum_eq_zero_iff_of_nonneg nn).mp zero w hw⟩⟩

/-- Se usa la igualdad en las dos orientaciones del par. -/
theorem perfilesIgualdad (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ v ∈ U, D.degIn U v = 10) (c : Cortas D U)
    (h : Igualdad D U) {v w : V} (hv : v ∈ U) (hw : w ∈ D.nonIn U v) :
    NuevePerfiles (sal D U v w) (ent D U v w) (camino D U v w) (camino D U w v) ∧
      sal D U v w = ent D U v w ∧ sal D U v w ≤ 2 := by
  obtain ⟨wu,ne,na⟩ := mem_nonIn.mp hw
  have vw : v ∈ D.nonIn U w := mem_nonIn.mpr
    ⟨hv,ne.symm,fun hvw => na ((D.adj_comm w v).mpr hvw)⟩
  have hs : sal D U w v = sal D U v w := by rw [sal,sal,inter_comm]
  have he : ent D U w v = ent D U v w := by rw [ent,ent,inter_comm]
  obtain ⟨p1,p2,eq⟩ := (marcasIgualdad D U ht hn hu reg c h hv).2.2 w hw
  have op := (marcasIgualdad D U ht hn hu reg c h wu).2.2 v vw
  rw [hs,he] at op
  have P := (salidaM D ht hn v).nn w
  have Q := (entradaM D ht hn v).nn w
  have a := clasificarIgual _ _ _ _ P.1 Q.1 P.2 Q.2 p1 p2 op.1 op.2.1
    (techoComun D hv hu reg c ht hn hw) eq op.2.2
  exact ⟨a,by unfold NuevePerfiles at a; omega⟩

end K63.Puro.Red31
#print axioms K63.Puro.Red31.marcasIgualdad
#print axioms K63.Puro.Red31.perfilesIgualdad
