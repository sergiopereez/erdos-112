import Tope42
import Mixto30

/-! Orden 41. Se corrige el recuento en lados de seis con el defecto de traza. -/
namespace K63.Puro.Red31
open Finset OGraph K63.Extra K63.Puro.Red42
open scoped Classical
set_option maxHeartbeats 2200000
variable {V : Type} (D : OGraph V)

theorem exceso41 {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 7)
    (hs : S.card = 6) :
    (∑ w ∈ X, (D.degIn S w - 2)) + 2*X.card ≤ D.between S X + 12 := by
  let Y := X.filter fun w => 2 < D.degIn S w
  have sub : X \ Y ⊆ X := sdiff_subset
  have cut := lemma2 ht hi (disjoint_of_subset_right sub hd)
    (by rw [hs]; exact hn.mono (union_subset_union (Subset.refl _) sub))
  have val (w : V) (hw : w ∈ Y) : D.degIn S w = (D.degIn S w - 2) + 2 :=
    (Nat.sub_add_cancel (Nat.le_of_lt (mem_filter.mp hw).2)).symm
  have part : D.between S (X \ Y) + D.between S Y = D.between S X :=
    sum_sdiff (show Y ⊆ X from filter_subset _ _)
  have size := card_sdiff_add_card_eq_card (show Y ⊆ X from filter_subset _ _)
  have count : (∑ w ∈ Y, (D.degIn S w - 2)) = ∑ w ∈ X, (D.degIn S w - 2) := by
    unfold Y
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> omega
  have byY : D.between S Y = (∑ w ∈ X, (D.degIn S w - 2)) + Y.card * 2 := by
    rw [between,sum_congr rfl val,sum_add_distrib,count,sum_const,smul_eq_mul]
  omega

/-- En las dos orientaciones, la parte antisimétrica desaparece. -/
def reparte41 (a j : ℤ) := 3*(a-j)^2 + (a-j)*(a+j-2)

private theorem tabla41 : ∀ a b j : Fin 8,
    1 ≤ a.val+b.val → a.val+b.val ≤ 6 → a.val+b.val+j.val ≤ 7 →
    6*((a.val:ℤ)^2 - (b.val:ℤ)^2) ≤ 6*(3*(a.val:ℤ) - b.val - 2 +
      2*((if a.val+b.val = 1 then (if a.val = 0 then 1 else 0) else 0 : ℕ) : ℤ)) +
      14*((a.val+b.val - 2 : ℕ):ℤ) + reparte41 a.val j.val := by
  decide +kernel

private theorem afinado41 (a b j : ℤ) (n : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = n) (pos : 1 ≤ n) (cap : n ≤ 6)
    (hj : 0 ≤ j) (op : a+b+j ≤ 7) :
    6*(a^2 - b^2) ≤ 6*(3*a - b - 2 +
      2*((if n = 1 then (if a = 0 then 1 else 0) else 0 : ℕ) : ℤ)) +
      14*((n - 2 : ℕ):ℤ) + reparte41 a j := by
  have t := tabla41 ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩ ⟨j.toNat,by omega⟩
  dsimp only at t
  specialize t (by omega) (by omega) (by omega)
  rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg hj,
      show a.toNat+b.toNat=n by omega] at t
  simp only [show (a.toNat=0) ↔ (a=0) by omega] at t
  exact t

theorem seisAfinado {S X : Finset V} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) 7)
    (hs : S.card = 6)
    (i k j : V → ℤ) (op : ∀ w ∈ X, i w + k w + j w ≤ 7)
    (nn : ∀ w ∈ X, 0 ≤ i w ∧ 0 ≤ k w ∧ 0 ≤ j w)
    (eq : ∀ w ∈ X, i w + k w = D.degIn S w)
    (ind : ∀ s ∈ S, D.IsIndep ((privados D S X s).filter fun w => i w = 0)) :
    6*(∑ w ∈ X, ((i w)^2 - (k w)^2)) ≤
      24*(∑ w ∈ X, i w) + 8*(D.between S X:ℤ) + 240 - 40*(X.card:ℤ) +
      (∑ w ∈ X, reparte41 (i w) (j w)) := by
  let f (w : V) : ℕ := if i w = 0 then 1 else 0
  let g (w : V) : ℕ := if D.degIn S w = 1 then f w else 0
  let q (w : V) : ℕ := D.degIn S w - 2
  have cap (s : V) (h : s ∈ S) : (∑ w ∈ privados D S X s, f w) ≤ 1 := by
    have no := librePZ D hi hd hn (r:=0) (by omega) s h
    have sm := no.card_lt ((filter_subset _ _).trans subset_union_left) (ind s h)
    rw [card_filter] at sm
    exact Nat.le_of_lt_succ sm
  have h := sum_le_card_nsmul S (fun s => ∑ w ∈ privados D S X s, f w) 1 cap
  rw [sum_priv,hs, smul_eq_mul] at h
  have bound : (∑ w ∈ X, (g w : ℤ)) ≤ 6 := by
    rw [← castSumaM]
    exact_mod_cast (show (∑ w ∈ X, g w) ≤ 6 from h)
  have ext : (∑ w ∈ X, q w) + 2*X.card ≤ D.between S X + 12 := exceso41 D ht hi hd hn hs
  have exz : (∑ w ∈ X, (q w : ℤ)) + 2*(X.card:ℤ) ≤ (D.between S X : ℤ) + 12 := by
    rw [← castSumaM]
    exact_mod_cast ext
  have both := sum_congr rfl eq
  rw [sum_add_distrib,← castSumaM] at both
  change (∑ w ∈ X, i w) + (∑ w ∈ X, k w) = (D.between S X : ℤ) at both
  have point (w : V) (hw : w ∈ X) :
      6*((i w)^2 - (k w)^2) ≤ 6*(3*i w - k w - 2 + 2*(g w : ℤ)) + 14*(q w : ℤ) +
      reparte41 (i w) (j w) := by
    have pos : 1 ≤ D.degIn S w := by
      by_contra! h
      have ind : D.IsIndep (insert w S) := by
        apply isIndep_insert hi
        intro a ha aw
        have u : a ∈ D.nbIn S w := mem_nbIn.mpr ⟨ha,aw⟩
        exact (not_lt.mpr (card_pos.mpr ⟨a,u⟩)) h
      have size := hn.card_lt (insert_subset (mem_union_right _ hw) subset_union_left) ind
      rw [card_insert_of_notMem (disjoint_right.mp hd hw), hs] at size
      omega
    have cap : D.degIn S w ≤ S.card := card_le_card (filter_subset _ _)
    exact afinado41 _ _ _ _ (nn w hw).1 (nn w hw).2.1 (eq w hw) pos (by omega) (nn w hw).2.2 (op w hw)
  have total := sum_le_sum point
  rw [zfactorM,sum_add_distrib,sum_add_distrib,zfactorM,zfactorM] at total
  conv_rhs at total =>
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,zfactorM,
      sum_const,nsmul_eq_mul,zfactorM]
  omega

theorem corte41 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 41) (reg : ∀ v ∈ U, D.degIn U v = 12) {v : V} (hv : v ∈ U) :
    let X := D.nonIn U v
    X.card = 28 ∧ D.between (D.outIn U v) X + D.arcsIn X = 168 ∧
                  D.between (D.inIn U v) X + D.arcsIn X = 168 := by
  have sm (S : Finset V) (su : S ⊆ U) : (∑ x ∈ S, D.degIn U x) = S.card * 12 := by
    rw [sum_congr rfl (fun x hx => reg x (su hx)),sum_const,smul_eq_mul]
  have e := sm U (Subset.refl _)
  change D.between U U = U.card * 12 at e
  rw [D.between_self,hu] at e
  obtain ⟨eq1,eq2⟩ := cost D hv ht
  rw [sm _ (D.inIn_subset U v)] at eq1
  rw [sm _ (D.outIn_subset U v)] at eq2
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn Rigidez.k6 hv
  have d := reg v hv
  rw [D.degIn_eq] at d
  exact ⟨by omega,by omega,by omega⟩

private theorem zfactor41 (U : Finset V) (f : V → ℤ) (a : ℤ) :
    (∑ x ∈ U, a*f x) = a * ∑ x ∈ U, f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, mul_add,ih]

private theorem cuadratica41 (t : ℤ) : 7*t - 12 ≤ t^2 := by
  by_cases h : t ≤ 3
  · nlinarith only [mul_nonneg (show 0 ≤ 3-t by omega) (show 0 ≤ 4-t by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ t-4 by omega)]

theorem vecinos41 {U : Finset V} (ht : ¬ D.HasTT) {v : V}
    (deg : D.degIn U v = 12) :
    (∑ w ∈ D.nbIn U v, saldo D U v w) ≤
      144 - 7*((∑ w ∈ D.nbIn U v, camino D U v w) + (∑ w ∈ D.nbIn U v, camino D U w v)) := by
  have point (w : V) (hw : w ∈ D.nbIn U v) :
      saldo D U v w ≤ 12 - 7*(camino D U v w + camino D U w v) := by
    obtain ⟨i,j,h⟩ := ady D ht hw
    have q := cuadratica41 (camino D U v w + camino D U w v)
    unfold saldo
    rw [i,j]
    rcases h with h|h <;> rw [h] at q ⊢ <;> norm_num at q ⊢ <;> omega
  unfold degIn at deg
  have bound := sum_le_sum point
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,deg,zfactor41,sum_add_distrib] at bound
  exact bound

theorem regularFila41 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 41) (reg : ∀ v ∈ U, D.degIn U v = 12) {v : V} (hv : v ∈ U) :
    6*cuentaFila D U v + 100*(D.arcsIn (D.nonIn U v) : ℤ) ≤ 12232 := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 6 ∧ (D.inIn U x).card = 6 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn Rigidez.k6 hx
    omega
  obtain ⟨a,b⟩ := r v hv
  obtain ⟨i,j,z⟩ := diagonal6 D U v a b
  obtain ⟨ia,ja,ka,la⟩ := suma36 D r hv
  have inz : (∑ w ∈ D.nbIn U v, sal D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).1
  have jnz : (∑ w ∈ D.nbIn U v, ent D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).2.1
  rw [parte D U hv,i,inz] at ia
  rw [parte D U hv,j,jnz] at ja
  rw [parte D U hv,z] at ka la
  obtain ⟨hx,ca,cb⟩ := corte41 D U ht hn hu reg hv
  have xu := D.nonIn_subset U v
  have sa := D.outIn_subset U v
  have sb := D.inIn_subset U v
  have eqa (w : V) (_ : w ∈ D.nonIn U v) :
      sal D U v w + camino D U v w = D.degIn (D.outIn U v) w := deg_subset D sa w
  have eqb (w : V) (_ : w ∈ D.nonIn U v) :
      ent D U v w + camino D U w v = D.degIn (D.inIn U v) w := by
    unfold ent camino
    rw [add_comm,inter_comm (D.outIn U w)]
    exact deg_subset D sb w
  have siete (w : V) (hw : w ∈ D.nonIn U v) :
      sal D U v w + camino D U v w + ent D U v w + camino D U w v ≤ 7 := by
    obtain ⟨wu,_,e⟩ := mem_nonIn.mp hw
    obtain ⟨_,_,_,_⟩ := local_bounds ht (hn.nonIn hv) forces_5_23 hw
    have := reg w wu
    have := D.degIn_eq (D.nonIn U v) w
    have := D.degIn_split U (show ¬ D.Adj v w from fun h => e ((D.adj_comm w v).mpr h))
    have := eqa w hw
    have := eqb w hw
    omega
  have x1 := seisAfinado D ht (isIndep_outIn ht U v) (D.disjoint_outIn_nonIn U v)
    (hn.mono (union_subset sa xu)) a (sal D U v) (camino D U v) (ent D U v)
    (fun w hw => by have := siete w hw; unfold camino at *; omega)
    (fun _ _ => by unfold sal camino ent; omega) eqa (indSal D ht v xu)
  have x2 := seisAfinado D ht (isIndep_inIn ht U v) (D.disjoint_inIn_nonIn U v)
    (hn.mono (union_subset sb xu)) b (ent D U v) (fun w => camino D U w v) (sal D U v)
    (fun w hw => by have := siete w hw; unfold camino at *; omega)
    (fun _ _ => by unfold ent camino sal; omega) eqb (indEnt D ht v xu)
  have both := sum_congr rfl eqa
  have both' := sum_congr rfl eqb
  rw [sum_add_distrib,← castSumaM] at both both'
  change _ = (D.between (D.outIn U v) (D.nonIn U v):ℤ) at both
  change _ = (D.between (D.inIn U v) (D.nonIn U v):ℤ) at both'
  have n := vecinos41 D ht (reg v hv)
  have d : saldo D U v v = 72 := by unfold saldo; rw [i,j,z]; rfl
  have sq (w : V) : reparte41 (ent D U v w) (sal D U v w) =
      6*(sal D U v w - ent D U v w)^2 - reparte41 (sal D U v w) (ent D U v w) := by
    unfold reparte41
    ring
  simp only [sq,sum_sub_distrib,zfactorM] at x2
  have le : (∑ w ∈ D.nonIn U v, (sal D U v w - ent D U v w)^2) ≤
      (∑ w ∈ U, (sal D U v w - ent D U v w)^2) :=
    sum_le_sum_of_subset_of_nonneg xu (fun _ _ _ => sq_nonneg _)
  rw [cuentaFila,parte D U hv (saldo D U v),d]
  simp only [saldo,sum_add_distrib,sum_sub_distrib] at x1 x2 n ⊢
  omega

theorem suma41 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 41) (reg : ∀ v ∈ U, D.degIn U v = 12) :
    (∑ v ∈ U, D.arcsIn (D.nonIn U v)) ≤ 5015 := by
  have s := sum_le_sum (fun v hv => regularFila41 D U ht hn hu reg hv)
  rw [sum_add_distrib,zfactorM,cuentaFilaTotal,zfactorM,← castSumaM,sum_const,nsmul_eq_mul,hu] at s
  omega

private theorem parSuma (f : V → ℤ) (p : ∀ w, Even (f w)) (U : Finset V) :
    Even (∑ w ∈ U, f w) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [sum_insert hx]
    exact (p x).add ih

theorem par41 (U : Finset V)
    (r : ∀ x ∈ U, (D.outIn U x).card = 6 ∧ (D.inIn U x).card = 6)
    (v : V) (hv : v ∈ U) : Even (cuentaFila D U v) := by
  let f (w : V) := saldo D U v w - (sal D U v w - ent D U v w)^2 +
      camino D U v w + camino D U w v
  have p (w : V) : Even (f w) := by
    have e : f w = ((sal D U v w)*(ent D U v w) + (sal D U v w)*(ent D U v w)) -
        camino D U v w*(camino D U v w-1) - camino D U w v*(camino D U w v-1) := by
      unfold f saldo
      ring
    rw [e]
    exact (Even.sub (Even.sub ⟨_,rfl⟩ (Int.even_mul_pred_self _)) (Int.even_mul_pred_self _))
  have s := parSuma f p U
  obtain ⟨_,_,k,l⟩ := suma36 D r hv
  unfold f at s
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,k,l,Int.even_iff] at s
  rw [cuentaFila,Int.even_iff]
  omega

theorem tope41 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 41) (reg : ∀ v ∈ U, D.degIn U v = 12) :
    (∃ v ∈ U, D.arcsIn (D.nonIn U v) ≤ 121) ∨
    31 ≤ (U.filter fun v => D.arcsIn (D.nonIn U v) = 122).card := by
  by_cases h : ∃ v ∈ U, D.arcsIn (D.nonIn U v) ≤ 121
  · exact Or.inl h
  right
  push Not at h
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 6 ∧ (D.inIn U x).card = 6 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn Rigidez.k6 hx
    omega
  have p (v : V) (hv : v ∈ U) :
      cuentaFila D U v + 12 ≤
        16*((if D.arcsIn (D.nonIn U v) = 122 then 1 else 0 : ℕ):ℤ) := by
    have := h v hv
    have := regularFila41 D U ht hn hu reg hv
    obtain ⟨a,e⟩ := par41 D U r v hv
    split_ifs <;> omega
  have s := sum_le_sum p
  rw [sum_add_distrib,cuentaFilaTotal,sum_const,nsmul_eq_mul,hu,
      zfactorM,← castSumaM,← card_filter] at s
  omega

end K63.Puro.Red31
#print axioms K63.Puro.Red31.suma41
#print axioms K63.Puro.Red31.tope41
