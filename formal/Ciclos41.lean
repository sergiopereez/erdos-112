import Tope41

/-! Divisibilidad por tres de las incidencias de triángulos. -/
namespace K63.Puro.Red31
open Finset OGraph K63.Extra K63.Puro.Red42
open scoped Classical
set_option maxHeartbeats 1500000
variable {V : Type} (D : OGraph V)

private theorem triple (f : V → V → V → ℤ)
    (rot : ∀ a b c, f a b c = f b c a)
    (zero : ∀ a b, f a a b = 0) (U : Finset V) :
    3 ∣ ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, f a b c := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have z1 (i : V) : f i x x = 0 := (rot i x x).trans (zero x i)
    have z2 (i : V) : f x i x = 0 := (rot x i x).trans (z1 i)
    have h1 : (∑ i ∈ U, ∑ j ∈ U, f i j x) = ∑ i ∈ U, ∑ j ∈ U, f x i j := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (rot x i j).symm
    have h2 : (∑ i ∈ U, ∑ j ∈ U, f i x j) = ∑ i ∈ U, ∑ j ∈ U, f x i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => rot j x i
    simp only [sum_insert hx,sum_add_distrib,zero,z1,z2,sum_const_zero,zero_add,h1,h2]
    omega

noncomputable def vuelta (a b c : V) := matriz D b a * (matriz D a c * matriz D c b)

theorem tripleVueltas (U : Finset V) :
    3 ∣ ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, vuelta D a b c :=
  triple (vuelta D) (fun _ _ _ => by unfold vuelta; ring)
    (fun x _ => by simp [vuelta,matriz,D.irrefl x]) U

theorem modTres41 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 41) (reg : ∀ v ∈ U, D.degIn U v = 12) :
    3 ∣ (∑ v ∈ U, D.arcsIn (D.nonIn U v)) := by
  have r (x : V) (hx : x ∈ U) : (D.outIn U x).card = 6 ∧ (D.inIn U x).card = 6 := by
    have d := reg x hx
    rw [D.degIn_eq] at d
    obtain ⟨_,_,_,_⟩ := local_bounds ht hn Rigidez.k6 hx
    omega
  have eq (v : V) (hv : v ∈ U) :
      (∑ w ∈ U, ∑ c ∈ U, vuelta D v w c) = (D.arcsIn (D.nonIn U v):ℤ) - 102 := by
    have same : (∑ w ∈ U, ∑ c ∈ U, vuelta D v w c) =
        ∑ w ∈ D.nbIn U v, camino D U v w := by
      rw [nbIn,sum_filter]
      refine sum_congr rfl fun w _ => ?_
      unfold vuelta
      rw [zfactorM,← camino_eq]
      by_cases a : D.arc w v
      · have ad : D.Adj w v := Or.inl a
        simp [matriz,a,ad]
      by_cases b : D.arc v w
      · have h : Disjoint (D.outIn U v) (D.inIn U w) := by
          exact disjoint_left.mpr fun z u t =>
            ht ⟨v,z,w,(mem_outIn.mp u).2,(mem_inIn.mp t).2,b⟩
        simp [matriz,a,camino,disjoint_iff_inter_eq_empty.mp h]
      · simp [matriz,a,Adj,b]
    obtain ⟨i,j⟩ := r v hv
    obtain ⟨s,_,k⟩ := diagonal6 D U v i j
    obtain ⟨a,_,c,_⟩ := suma36 D r hv
    have no : (∑ w ∈ D.nbIn U v, sal D U v w) = 0 := sum_eq_zero fun _ hw => (ady D ht hw).1
    rw [parte D U hv,s,no] at a
    rw [parte D U hv,k] at c
    have e (w : V) (_ : w ∈ D.nonIn U v) :
        sal D U v w + camino D U v w = D.degIn (D.outIn U v) w :=
      deg_subset D (D.outIn_subset U v) w
    have q := sum_congr rfl e
    rw [sum_add_distrib,← castSumaM] at q
    change _ = (D.between (D.outIn U v) (D.nonIn U v):ℤ) at q
    have := (corte41 D U ht hn hu reg hv).2.1
    omega
  have t := tripleVueltas D U
  rw [sum_congr rfl eq,sum_sub_distrib,← castSumaM,sum_const,nsmul_eq_mul,hu] at t
  omega

theorem regular41 (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 7)
    (hu : U.card = 41) (reg : ∀ v ∈ U, D.degIn U v = 12) :
    (∑ v ∈ U, D.arcsIn (D.nonIn U v)) ≤ 5013 ∧
    ((∃ v ∈ U, D.arcsIn (D.nonIn U v) ≤ 121) ∨
    33 ≤ (U.filter fun v => D.arcsIn (D.nonIn U v) = 122).card) := by
  have m := modTres41 D U ht hn hu reg
  have := suma41 D U ht hn hu reg
  refine ⟨by omega,?_⟩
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
      cuentaFila D U v + 16*(D.arcsIn (D.nonIn U v):ℤ) ≤ 1956 := by
    have := h v hv
    have := regularFila41 D U ht hn hu reg hv
    obtain ⟨a,e⟩ := par41 D U r v hv
    omega
  have s := sum_le_sum p
  rw [sum_add_distrib,cuentaFilaTotal,zfactorM,← castSumaM,sum_const,nsmul_eq_mul,hu] at s
  have q (v : V) (hv : v ∈ U) :
      123 ≤ D.arcsIn (D.nonIn U v) + (if D.arcsIn (D.nonIn U v) = 122 then 1 else 0 : ℕ) := by
    have := h v hv
    split_ifs <;> omega
  have l := sum_le_sum q
  rw [sum_const,smul_eq_mul,hu,sum_add_distrib,← card_filter] at l
  omega
end K63.Puro.Red31
#print axioms K63.Puro.Red31.regular41
