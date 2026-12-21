import Regular31

/-!
En orden 42, en el caso regular, los núcleos no pueden tener todos
128 arcos. Se adapta el argumento por filas de Filas31 y Regular31.
El paso global usa la identidad de cuarto grado de Traza31.
-/

namespace K63.Puro
open Finset OGraph K63.Extra Red31
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

namespace Red42

private theorem all6 {S U : Finset V} (su : S ⊆ U) (hs : S.card = 6)
    (R : V → V → Prop) (h : ∀ z ∈ S, (U.filter fun w => R w z).card = 6) :
    (∑ w ∈ U, ((S ∩ U.filter (R w)).card:ℤ)) = 36 := by
  have c (W : Finset V) : (W.card : ℤ) = ∑ _x ∈ W, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  have e (w : V) : S ∩ U.filter (R w) = S.filter (R w) := by
    ext z
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,su h.1,h.2⟩⟩
  have d (z : V) (hz : z ∈ S) : (∑ w ∈ U, if R w z then (1:ℤ) else 0) = 6 := by
    rw [← sum_filter,← c,h z hz]
    rfl
  simp only [e,c,sum_filter]
  rw [sum_comm,sum_congr rfl d,sum_const,nsmul_eq_mul,hs]
  rfl

theorem suma36 {U : Finset V}
    (reg : ∀ v ∈ U, (D.outIn U v).card = 6 ∧ (D.inIn U v).card = 6)
    {v : V} (hv : v ∈ U) :
    (∑ w ∈ U, sal D U v w) = 36 ∧ (∑ w ∈ U, ent D U v w) = 36 ∧
    (∑ w ∈ U, camino D U v w) = 36 ∧ (∑ w ∈ U, camino D U w v) = 36 := by
  have a := D.outIn_subset U v
  have b := D.inIn_subset U v
  obtain ⟨ha,hb⟩ := reg v hv
  refine ⟨all6 a ha D.arc (fun z hz => (reg z (a hz)).2),
    all6 b hb (fun w z => D.arc z w) (fun z hz => (reg z (b hz)).1),
    all6 a ha (fun w z => D.arc z w) (fun z hz => (reg z (a hz)).1),?_⟩
  unfold camino
  simp_rw [inter_comm _ (D.inIn U v)]
  exact all6 b hb D.arc (fun z hz => (reg z (b hz)).2)

private theorem vacio {A B : Finset V} (e : ∀ w ∈ A, w ∉ B) :
    ((A ∩ B).card:ℤ) = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr e),card_empty]
  rfl

theorem diagonal6 (U : Finset V) (v : V) (a : (D.outIn U v).card = 6)
    (b : (D.inIn U v).card = 6) :
    sal D U v v = 6 ∧ ent D U v v = 6 ∧ camino D U v v = 0 := by
  refine ⟨by simp [sal,a],by simp [ent,b],vacio fun w hw h => ?_⟩
  exact D.asymm _ _ (mem_outIn.mp hw).2 (mem_inIn.mp h).2

private theorem castSuma (U : Finset V) (f : V → ℕ) :
    ((∑ w ∈ U, f w : ℕ) : ℤ) = ∑ w ∈ U, (f w : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [sum_insert hx,sum_insert hx, Nat.cast_add,ih]

theorem unoDos42 {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 7)
    (hs : S.card = 6) (hx : X.card = 29) (hc : D.between S X = 46)
    (w : V) (hw : w ∈ X) : 1 ≤ D.degIn S w ∧ D.degIn S w ≤ 2 := by
  constructor
  · by_contra! h
    have ind : D.IsIndep (insert w S) := by
      apply isIndep_insert hi
      intro a ha aw
      have g : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
      exact (not_lt.mpr (card_pos.mpr ⟨a,g⟩)) h
    have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
    rw [card_insert_of_notMem (disjoint_right.mp hd hw), hs] at size
    omega
  · have cut := lemma2 ht hi (disjoint_of_subset_right (erase_subset w X) hd)
      (by rw [hs]; exact hn.mono (union_subset_union (Subset.refl _) (erase_subset w X)))
    rw [card_erase_of_mem hw,hx,hs] at cut
    have eq : D.between S (X.erase w) + D.degIn S w = 46 :=
      (sum_erase_add X (D.degIn S) hw).trans hc
    omega

theorem cuadrado42 {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 7)
    (hs : S.card = 6) (hx : X.card = 29) (hc : D.between S X = 46)
    (i k : V → ℤ) (nn : ∀ w ∈ X, 0 ≤ i w ∧ 0 ≤ k w)
    (eq : ∀ w ∈ X, i w + k w = D.degIn S w)
    (sum : (∑ w ∈ X, i w) = 30)
    (ind : ∀ s ∈ S, D.IsIndep ((privados D S X s).filter fun w => i w = 0)) :
    (∑ w ∈ X, k w) = 16 ∧ (∑ w ∈ X, ((i w)^2 - (k w)^2)) ≤ 28 := by
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn S w = 1 then f w else 0
  have cap (s : V) (h : s ∈ S) : (∑ w ∈ privados D S X s, f w) ≤ 1 := by
    have no := librePZ D hi hd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (ind s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul S (fun s => ∑ w ∈ privados D S X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 6 := by
    rw [← castSuma]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 6 from h)
  have both := sum_congr rfl eq
  rw [sum_add_distrib,sum,← castSuma] at both
  change 30 + (∑ w ∈ X, k w) = (D.between S X : ℤ) at both
  rw [hc] at both
  have t : (∑ w ∈ X, k w) = 16 := by omega
  have point (w : V) (hw : w ∈ X) :
      (i w)^2 - (k w)^2 ≤ i w + i w + i w - k w - 2 + (g w : ℤ) + (g w : ℤ) := by
    have q := unoDos42 D ht hi hd hn hs hx hc w hw
    have ii := nn w hw
    have e := eq w hw
    have cases : (i w = 0 ∧ k w = 1) ∨ (i w = 1 ∧ k w = 0) ∨
        (i w = 2 ∧ k w = 0) ∨ (i w = 1 ∧ k w = 1) ∨ (i w = 0 ∧ k w = 2) := by omega
    rcases cases with a|a|a|a|a <;> obtain ⟨u,v⟩ := a <;>
      rw [u,v] <;> unfold g f <;> split_ifs <;> norm_num
    omega
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib] at total
  conv_rhs at total =>
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum,t,sum_const,hx]
  norm_num at total
  exact ⟨t,by rw [sum_sub_distrib]; omega⟩
private theorem zfactor (U : Finset V) (f : V → ℤ) (a : ℤ) :
    (∑ x ∈ U, a*f x) = a * ∑ x ∈ U, f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, mul_add,ih]


/-- La desigualdad t² ≥ 7t−12 vale para todo entero t. -/
private theorem parabolica (t : ℤ) : -t^2 ≤ 12-7*t := by
  by_cases a : t ≤ 3
  · have b : t ≤ 4 := by omega
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a) (sub_nonpos.mpr b)]
  · have c : 4 ≤ t := by omega
    have d : 3 ≤ t := by omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d)]

theorem vecinos42 {U : Finset V} (ht : ¬ D.HasTT) {v : V}
    (deg : D.degIn U v = 12)
    (k : (∑ w ∈ D.nbIn U v, camino D U v w) = 20)
    (l : (∑ w ∈ D.nbIn U v, camino D U w v) = 20) :
    (∑ w ∈ D.nbIn U v, saldo D U v w) ≤ -136 := by
  have eq (w : V) (hw : w ∈ D.nbIn U v) :
      saldo D U v w ≤ 12 - 7*(camino D U v w + camino D U w v) := by
    obtain ⟨i,j,h⟩ := ady D ht hw
    have a : saldo D U v w = -(camino D U v w + camino D U w v)^2 := by
      unfold saldo
      rcases h with h|h <;> rw [i,j,h] <;> ring
    rw [a]
    exact parabolica _
  unfold degIn at deg
  have q := sum_le_sum eq
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,deg,zfactor,sum_add_distrib,k,l] at q
  exact q

/-- La regularidad y los dos cortes mínimos fuerzan el tamaño del núcleo
y determinan ambos cortes cuando el núcleo alcanza los 128 arcos. -/
theorem cortes42 {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 42) (reg : ∀ v ∈ U, D.degIn U v = 12) {v : V} (hv : v ∈ U)
    (a : (D.outIn U v).card = 6) (b : (D.inIn U v).card = 6)
    (sat : 128 ≤ D.arcsIn (D.nonIn U v)) :
    (D.nonIn U v).card = 29 ∧ D.between (D.outIn U v) (D.nonIn U v) = 46 ∧
    D.between (D.inIn U v) (D.nonIn U v) = 46 := by
  have hx : (D.nonIn U v).card = 29 := by have := D.card_eq_of_mem hv; omega
  have xu := D.nonIn_subset U v
  have ca := lemma2 ht (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v)
    (by rw [a]; exact hn.mono (union_subset (D.outIn_subset U v) xu))
  have cb := lemma2 ht (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v)
    (by rw [b]; exact hn.mono (union_subset (D.inIn_subset U v) xu))
  have eq : ∑ x ∈ D.nonIn U v, D.degIn U x = ∑ _x ∈ D.nonIn U v, (12 : ℕ) :=
    sum_congr rfl fun x h => reg x (xu h)
  rw [D.sum_degIn_nonIn,D.between_self,sum_const,smul_eq_mul,hx] at eq
  exact ⟨hx,by omega,by omega⟩

theorem regularFila42 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 42) (reg : ∀ v ∈ U, D.degIn U v = 12) {v : V} (hv : v ∈ U)
    (sat : 128 ≤ D.arcsIn (D.nonIn U v)) :
    (∑ w ∈ U, saldo D U v w) ≤ -8 := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 6 ∧ (D.inIn U x).card = 6 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    have := hn.card_lt (D.outIn_subset U x) (isIndep_outIn ht _ _)
    have := hn.card_lt (D.inIn_subset U x) (isIndep_inIn ht _ _)
    omega
  obtain ⟨a,b⟩ := r v hv
  obtain ⟨i,j,z⟩ := diagonal6 D U v a b
  obtain ⟨ia,ja,ka,la⟩ := suma36 D r hv
  have inz : (∑ w ∈ D.nbIn U v, sal D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).1
  have jnz : (∑ w ∈ D.nbIn U v, ent D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).2.1
  rw [parte D U hv,i,inz] at ia
  rw [parte D U hv,j,jnz] at ja
  rw [parte D U hv,z] at ka la
  obtain ⟨hx,ca,cb⟩ := cortes42 D ht hn hu reg hv a b sat
  have xu := D.nonIn_subset U v
  have sa := D.outIn_subset U v
  have sb := D.inIn_subset U v
  obtain ⟨kx,x1⟩ := cuadrado42 D ht (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v)
    (hn.mono (union_subset sa xu)) a hx ca (sal D U v) (camino D U v)
    (fun _ _ => by unfold sal camino; omega)
    (fun w _ => deg_subset D sa w) (by omega) (indSal D ht v xu)
  have eql (w : V) (_ : w ∈ D.nonIn U v) :
      ent D U v w + camino D U w v = D.degIn (D.inIn U v) w := by
    unfold ent camino
    rw [add_comm,inter_comm (D.outIn U w)]
    exact deg_subset D sb w
  obtain ⟨lx,x2⟩ := cuadrado42 D ht (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v)
    (hn.mono (union_subset sb xu)) b hx cb (ent D U v) (fun w => camino D U w v)
    (fun _ _ => by unfold ent camino; omega)
    eql (by omega) (indEnt D ht v xu)
  have x3 : (∑ w ∈ D.nonIn U v, saldo D U v w) ≤ 56 := by
    simp only [saldo,sum_add_distrib,sum_sub_distrib] at x1 x2 ⊢
    omega
  have n := vecinos42 D ht (reg v hv) (by omega) (by omega)
  have d : saldo D U v v = 72 := by unfold saldo; rw [i,j,z]; rfl
  rw [parte D U hv,d]
  omega

end Red42

/-- Algún núcleo de 29 no vecinos induce a lo sumo 127 arcos. -/
theorem tope42 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 42) (reg : ∀ v ∈ U, D.degIn U v = 12) :
    ∃ v ∈ U, D.arcsIn (D.nonIn U v) ≤ 127 := by
  by_contra! h
  have fila (v : V) (hv : v ∈ U) : (∑ w ∈ U, saldo D U v w) ≤ -8 :=
    Red42.regularFila42 D U ht hn hu reg hv (by have := h v hv; omega)
  have n : ∀ v ∈ U, (∑ w ∈ U, saldo D U v w) ≤ 0 :=
    fun v hv => (fila v hv).trans (by decide)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have := (Red31.normal D U n).2 x hx
  have := fila x hx
  omega

end K63.Puro

#print axioms K63.Puro.tope42
