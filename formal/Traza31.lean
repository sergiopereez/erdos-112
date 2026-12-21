import Resumen31

/-!
Identidad de cuarto grado de la matriz de adyacencia. Se desarrolla en
sumas de enteros sobre el conjunto de vértices U, sin enumerar el tipo V.
-/

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1500000

variable {V : Type} (D : OGraph V)

noncomputable def sal (U : Finset V) (v w : V) : ℤ :=
  ((D.outIn U v ∩ D.outIn U w).card : ℤ)

noncomputable def ent (U : Finset V) (v w : V) : ℤ :=
  ((D.inIn U v ∩ D.inIn U w).card : ℤ)

noncomputable def camino (U : Finset V) (v w : V) : ℤ :=
  ((D.outIn U v ∩ D.inIn U w).card : ℤ)

noncomputable def matriz (v w : V) : ℤ := if D.arc v w then 1 else 0

private theorem cruce (U : Finset V) (f g : V → Prop) [DecidablePred f] [DecidablePred g] :
    ((U.filter f ∩ U.filter g).card : ℤ) =
      ∑ x ∈ U, (if f x then (1:ℤ) else 0)*(if g x then (1:ℤ) else 0) := by
  have eq : U.filter f ∩ U.filter g = U.filter (fun x => f x ∧ g x) := by
    ext x; simp only [mem_inter,mem_filter]; tauto
  have c (W : Finset V) : (W.card : ℤ) = ∑ _x ∈ W, (1:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_one]
  rw [eq,c,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : f x <;> by_cases b : g x <;> simp [a,b]

theorem sal_eq (U : Finset V) (v w : V) :
    sal D U v w = ∑ x ∈ U, matriz D v x * matriz D w x :=
  cruce U (D.arc v) (D.arc w)

theorem ent_eq (U : Finset V) (v w : V) :
    ent D U v w = ∑ x ∈ U, matriz D x v * matriz D x w :=
  cruce U (fun x => D.arc x v) (fun x => D.arc x w)

theorem camino_eq (U : Finset V) (v w : V) :
    camino D U v w = ∑ x ∈ U, matriz D v x * matriz D x w :=
  cruce U (D.arc v) (fun x => D.arc x w)

private theorem zMul (U : Finset V) (f : V → ℤ) (a : ℤ) :
    a * ∑ x ∈ U, f x = ∑ x ∈ U, a*f x := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih => rw [sum_insert hx,sum_insert hx, mul_add,ih]

private theorem zSum (U : Finset V) (f : V → ℤ) (a : ℤ) :
    (∑ x ∈ U, f x)*a = ∑ x ∈ U, f x*a := by
  rw [mul_comm,zMul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem permuta (U : Finset V) (f : V → V → V → V → ℤ) :
    (∑ v ∈ U, ∑ w ∈ U, ∑ x ∈ U, ∑ y ∈ U, f v w x y) =
      ∑ y ∈ U, ∑ x ∈ U, ∑ v ∈ U, ∑ w ∈ U, f v w x y := by
  have inner (v : V) (_ : v ∈ U) :
      (∑ w ∈ U, ∑ x ∈ U, ∑ y ∈ U, f v w x y) =
      ∑ y ∈ U, ∑ w ∈ U, ∑ x ∈ U, f v w x y := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_comm
  rw [sum_congr rfl inner, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

/-- La traza de (M Mᵗ)(Mᵗ M) es la suma de cuadrados de las entradas de M². -/
theorem traza (U : Finset V) :
    (∑ v ∈ U, ∑ w ∈ U, sal D U v w * ent D U v w) =
      ∑ v ∈ U, ∑ w ∈ U, (camino D U v w)^2 := by
  simp only [sal_eq,ent_eq,camino_eq,pow_two,zSum,zMul]
  rw [permuta U,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  ring

noncomputable def saldo (U : Finset V) (v w : V) : ℤ :=
  (sal D U v w)^2 + (ent D U v w)^2 - (camino D U v w)^2 - (camino D U w v)^2

/-- Identidad de normalidad en forma de suma de cuadrados. -/
theorem cuarto (U : Finset V) :
    (∑ v ∈ U, ∑ w ∈ U, (sal D U v w - ent D U v w)^2) =
      ∑ v ∈ U, ∑ w ∈ U, saldo D U v w := by
  have exp (x y : ℤ) : (x-y)^2 = x^2 + y^2 - x*y - x*y := by ring
  have swap : (∑ v ∈ U, ∑ w ∈ U, (camino D U w v)^2) =
      ∑ w ∈ U, ∑ v ∈ U, (camino D U w v)^2 := sum_comm
  simp only [exp,saldo,sum_sub_distrib,sum_add_distrib]
  rw [traza D U,swap]

private theorem nulo {U : Finset V} {f : V → ℤ} (h : (∑ v ∈ U, (f v)^2) ≤ 0) :
    ∀ v ∈ U, f v = 0 := by
  intro v hv
  have q := (single_le_sum (f:=fun y => (f y)^2) (fun y _ => sq_nonneg _) hv).trans h
  nlinarith only [q]

theorem normal (U : Finset V)
    (h : ∀ v ∈ U, (∑ w ∈ U, saldo D U v w) ≤ 0) :
    (∀ v ∈ U, ∀ w ∈ U, sal D U v w = ent D U v w) ∧
    (∀ v ∈ U, (∑ w ∈ U, saldo D U v w) = 0) := by
  have pos (v : V) (_ : v ∈ U) : 0 ≤ ∑ w ∈ U, (sal D U v w - ent D U v w)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have s := sum_le_sum h
  rw [sum_const_zero,← cuarto] at s
  constructor
  · intro v hv w hw
    have r := (single_le_sum pos hv).trans s
    exact sub_eq_zero.mp (nulo (f:=fun w => sal D U v w - ent D U v w) r w hw)
  · apply (sum_eq_sum_iff_of_le h).mp
    rw [sum_const_zero,← cuarto]
    exact le_antisymm s (sum_nonneg pos)

/-- La desigualdad por filas basta para obtener a la vez la normalidad
y tres triángulos por arista bajo la hipótesis de ausencia de TT. -/
theorem uniforme (U : Finset V)
    (h : ∀ v ∈ U, (∑ w ∈ U, saldo D U v w) +
      (∑ w ∈ D.nbIn U v, (camino D U v w + camino D U w v - 3)^2) ≤ 0) :
    (∀ v ∈ U, ∀ w ∈ U, sal D U v w = ent D U v w) ∧
    (∀ v ∈ U, ∀ w ∈ D.nbIn U v, camino D U v w + camino D U w v = 3) := by
  have row (v : V) (hv : v ∈ U) : (∑ w ∈ U, saldo D U v w) ≤ 0 := by
    have nn : 0 ≤ ∑ w ∈ D.nbIn U v, (camino D U v w + camino D U w v - 3)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have := h v hv
    omega
  obtain ⟨nm,eq⟩ := normal D U row
  refine ⟨nm,fun v hv w hw => ?_⟩
  have q := h v hv
  rw [eq v hv,zero_add] at q
  exact sub_eq_zero.mp (nulo (f:=fun w => camino D U v w + camino D U w v - 3) q w hw)

end K63.Puro.Red31

#print axioms K63.Puro.Red31.traza
#print axioms K63.Puro.Red31.cuarto
#print axioms K63.Puro.Red31.uniforme
