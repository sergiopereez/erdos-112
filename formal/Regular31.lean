import Filas31

/-!
En el caso regular saturado se cumplen todas las hipótesis de uniforme.
-/

namespace K63.Puro.Red31
open Finset OGraph K63.Extra
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

private theorem all5 {S U : Finset V} (su : S ⊆ U) (hs : S.card = 5)
    (R : V → V → Prop) (h : ∀ z ∈ S, (U.filter fun w => R w z).card = 5) :
    (∑ w ∈ U, ((S ∩ U.filter (R w)).card:ℤ)) = 25 := by
  have c (W : Finset V) : (W.card : ℤ) = ∑ _x ∈ W, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  have e (w : V) : S ∩ U.filter (R w) = S.filter (R w) := by
    ext z
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,su h.1,h.2⟩⟩
  have d (z : V) (hz : z ∈ S) : (∑ w ∈ U, if R w z then (1:ℤ) else 0) = 5 := by
    rw [← sum_filter,← c,h z hz]
    rfl
  simp only [e,c,sum_filter]
  rw [sum_comm,sum_congr rfl d,sum_const,nsmul_eq_mul,hs]
  rfl

theorem suma25 {U : Finset V}
    (reg : ∀ v ∈ U, (D.outIn U v).card = 5 ∧ (D.inIn U v).card = 5)
    {v : V} (hv : v ∈ U) :
    (∑ w ∈ U, sal D U v w) = 25 ∧ (∑ w ∈ U, ent D U v w) = 25 ∧
    (∑ w ∈ U, camino D U v w) = 25 ∧ (∑ w ∈ U, camino D U w v) = 25 := by
  have a := D.outIn_subset U v
  have b := D.inIn_subset U v
  obtain ⟨ha,hb⟩ := reg v hv
  refine ⟨all5 a ha D.arc (fun z hz => (reg z (a hz)).2),
    all5 b hb (fun w z => D.arc z w) (fun z hz => (reg z (b hz)).1),
    all5 a ha (fun w z => D.arc z w) (fun z hz => (reg z (a hz)).1),?_⟩
  unfold camino
  simp_rw [inter_comm _ (D.inIn U v)]
  exact all5 b hb D.arc (fun z hz => (reg z (b hz)).2)

private theorem vacio {A B : Finset V} (e : ∀ w ∈ A, w ∉ B) :
    ((A ∩ B).card:ℤ) = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr e),card_empty]
  rfl

theorem diagonal (U : Finset V) (v : V) (a : (D.outIn U v).card = 5)
    (b : (D.inIn U v).card = 5) :
    sal D U v v = 5 ∧ ent D U v v = 5 ∧ camino D U v v = 0 := by
  refine ⟨by simp [sal,a],by simp [ent,b],vacio fun w hw h => ?_⟩
  exact D.asymm _ _ (mem_outIn.mp hw).2 (mem_inIn.mp h).2

theorem ady {U : Finset V} (ht : ¬ D.HasTT) {v w : V} (hw : w ∈ D.nbIn U v) :
    sal D U v w = 0 ∧ ent D U v w = 0 ∧ (camino D U v w = 0 ∨ camino D U w v = 0) := by
  have e := (mem_nbIn.mp hw).2
  refine ⟨vacio fun z a b => ht (D.hasTT_of_in (mem_outIn.mp b).2 (mem_outIn.mp a).2 e),
    vacio fun z a b => ht (D.hasTT_of_out (mem_inIn.mp b).2 (mem_inIn.mp a).2 e),?_⟩
  rcases e with h|h
  · exact Or.inr (vacio fun z a b => ht ⟨w,z,v,(mem_outIn.mp a).2,(mem_inIn.mp b).2,h⟩)
  · exact Or.inl (vacio fun z a b => ht ⟨v,z,w,(mem_outIn.mp a).2,(mem_inIn.mp b).2,h⟩)

theorem deg_subset {S U : Finset V} (su : S ⊆ U) (w : V) :
    ((S ∩ D.outIn U w).card:ℤ) + ((S ∩ D.inIn U w).card:ℤ) = D.degIn S w := by
  have a : S ∩ D.outIn U w = D.outIn S w := by
    ext z
    simp only [mem_inter,mem_outIn]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,su h.1,h.2⟩⟩
  have b : S ∩ D.inIn U w = D.inIn S w := by
    ext z
    simp only [mem_inter,mem_inIn]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,su h.1,h.2⟩⟩
  rw [a,b,D.degIn_eq,Nat.cast_add]

theorem indSal {U : Finset V} (ht : ¬ D.HasTT) (v : V) {X : Finset V} (xu : X ⊆ U)
    (s : V) (hs : s ∈ D.outIn U v) :
    D.IsIndep ((privados D (D.outIn U v) X s).filter fun w => sal D U v w = 0) := by
  apply (isIndep_outIn ht U s).mono
  intro w hw
  obtain ⟨p,h⟩ := mem_filter.mp hw
  obtain ⟨wx,_,e⟩ := mem_filter.mp p
  apply mem_outIn.mpr
  refine ⟨xu wx,e.resolve_right fun a => ?_⟩
  have pos := card_pos.mpr ⟨s,mem_inter.mpr ⟨hs,mem_outIn.mpr ⟨D.outIn_subset U v hs,a⟩⟩⟩
  unfold sal at h
  omega

theorem indEnt {U : Finset V} (ht : ¬ D.HasTT) (v : V) {X : Finset V} (xu : X ⊆ U)
    (s : V) (hs : s ∈ D.inIn U v) :
    D.IsIndep ((privados D (D.inIn U v) X s).filter fun w => ent D U v w = 0) := by
  apply (isIndep_inIn ht U s).mono
  intro w hw
  obtain ⟨p,h⟩ := mem_filter.mp hw
  obtain ⟨wx,_,e⟩ := mem_filter.mp p
  apply mem_inIn.mpr
  refine ⟨xu wx,e.resolve_left fun a => ?_⟩
  have pos := card_pos.mpr ⟨s,mem_inter.mpr ⟨hs,mem_inIn.mpr ⟨D.inIn_subset U v hs,a⟩⟩⟩
  unfold ent at h
  omega

private theorem zfactor (U : Finset V) (f : V → ℤ) (a : ℤ) :
    (∑ x ∈ U, a*f x) = a * ∑ x ∈ U, f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, mul_add,ih]

theorem vecinos {U : Finset V} (ht : ¬ D.HasTT) {v : V}
    (deg : D.degIn U v = 10)
    (k : (∑ w ∈ D.nbIn U v, camino D U v w) = 15)
    (l : (∑ w ∈ D.nbIn U v, camino D U w v) = 15) :
    (∑ w ∈ D.nbIn U v, saldo D U v w) +
      (∑ w ∈ D.nbIn U v, (camino D U v w + camino D U w v - 3)^2) = -90 := by
  have eq (w : V) (hw : w ∈ D.nbIn U v) :
      saldo D U v w + (camino D U v w + camino D U w v - 3)^2 =
       9 - 6*(camino D U v w + camino D U w v) := by
    obtain ⟨i,j,h⟩ := ady D ht hw
    unfold saldo
    rcases h with h|h <;> rw [i,j,h] <;> ring
  unfold degIn at deg
  rw [← sum_add_distrib,sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul,
    deg,zfactor,sum_add_distrib,k,l]
  rfl

theorem regularFila (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (reg : ∀ v ∈ U, D.degIn U v = 10) {v : V} (hv : v ∈ U)
    (sat : D.arcsIn (D.nonIn U v) = 70) :
    (∑ w ∈ U, saldo D U v w) +
      (∑ w ∈ D.nbIn U v, (camino D U v w + camino D U w v - 3)^2) ≤ 0 := by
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
  obtain ⟨hx,_,_,cut⟩ := alto D ht hn hu hv (reg v hv)
  obtain ⟨ca,cb⟩ := cut sat
  have xu := D.nonIn_subset U v
  have sa := D.outIn_subset U v
  have sb := D.inIn_subset U v
  obtain ⟨kx,x1⟩ := cuadrado D ht (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v)
    (hn.mono (union_subset sa xu)) a hx ca (sal D U v) (camino D U v)
    (fun _ _ => by unfold sal camino; omega)
    (fun w _ => deg_subset D sa w) (by omega) (indSal D ht v xu)
  have eql (w : V) (_ : w ∈ D.nonIn U v) :
      ent D U v w + camino D U w v = D.degIn (D.inIn U v) w := by
    unfold ent camino
    rw [add_comm,inter_comm (D.outIn U w)]
    exact deg_subset D sb w
  obtain ⟨lx,x2⟩ := cuadrado D ht (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v)
    (hn.mono (union_subset sb xu)) b hx cb (ent D U v) (fun w => camino D U w v)
    (fun _ _ => by unfold ent camino; omega)
    eql (by omega) (indEnt D ht v xu)
  have x3 : (∑ w ∈ D.nonIn U v, saldo D U v w) ≤ 40 := by
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at x1 x2 ⊢
    omega
  have n := vecinos D ht (reg v hv) (by omega) (by omega)
  have d : saldo D U v v = 50 := by unfold saldo; rw [i,j,z]; rfl
  rw [parte D U hv,d]
  omega

/-- El caso regular saturado fuerza normalidad y exactamente tres triángulos
por cada arista. -/
theorem regular31 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (reg : ∀ v ∈ U, D.degIn U v = 10)
    (sat : ∀ v ∈ U, D.arcsIn (D.nonIn U v) = 70) :
    (∀ v ∈ U, ∀ w ∈ U, sal D U v w = ent D U v w) ∧
    (∀ v ∈ U, ∀ w ∈ D.nbIn U v, camino D U v w + camino D U w v = 3) :=
  uniforme D U fun v hv => regularFila D U ht hn hu reg hv (sat v hv)

end K63.Puro.Red31

#print axioms K63.Puro.Red31.regular31
