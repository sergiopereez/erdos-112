import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-!
Funciones lineales finitas en coordenadas naturales, con coeficientes enteros.
El árbol solo organiza el cálculo. La corrección no supone ningún orden
particular en los índices ni que aparezcan una sola vez.
-/
namespace Auditoria112.Cert

inductive Pol where
  | z
  | mon (i : ℕ) (a : ℤ)
  | par (p q : Pol)

open Pol

def valor (x : ℕ → ℕ) : Pol → ℤ
  | z => 0
  | mon i a => a * x i
  | par p q => valor x p + valor x q

def suma : Pol → Pol → Pol
  | z, q => q
  | p, z => p
  | mon i a, mon j b => if i = j then mon i (a+b) else par (mon i a) (mon j b)
  | par p q, par r s => par (suma p r) (suma q s)
  | p, q => par p q

def escala (k : ℕ) : Pol → Pol
  | z => z
  | mon i a => mon i (k*a)
  | par p q => par (escala k p) (escala k q)

def positivo : Pol → Bool
  | z => true
  | mon _ a => decide (0 ≤ a)
  | par p q => positivo p && positivo q

theorem valor_suma (x : ℕ → ℕ) (p q : Pol) :
    valor x (suma p q) = valor x p + valor x q := by
  induction p generalizing q with
  | z => simp [suma,valor]
  | mon i a =>
    cases q with
    | z => simp [suma,valor]
    | par r s => simp [suma,valor]
    | mon j b =>
      by_cases h : i = j
      · subst j
        simp [suma,valor,add_mul]
      · simp [suma,valor,h]
  | par p₁ p₂ hp hq =>
    cases q with
    | z => simp [suma,valor]
    | mon _ _ => simp [suma,valor]
    | par r s =>
      simp only [suma,valor,hp,hq]
      ring

theorem valor_escala (x : ℕ → ℕ) (k : ℕ) (p : Pol) :
    valor x (escala k p) = (k:ℤ)*valor x p := by
  induction p <;> simp [escala,valor, *,mul_add,mul_assoc]

theorem valor_positivo (x : ℕ → ℕ) (p : Pol) (h : positivo p = true) :
    0 ≤ valor x p := by
  induction p with
  | z => exact le_refl _
  | mon i a =>
    simp [positivo] at h
    exact Int.mul_nonneg h (Int.natCast_nonneg _)
  | par p q hp hq =>
    simp [positivo] at h
    exact add_nonneg (hp h.1) (hq h.2)

structure Fila where
  pol : Pol
  cota : ℤ

abbrev Sistema := ℕ → Fila

def Valida (x : ℕ → ℕ) (f : Fila) : Prop := valor x f.pol ≤ f.cota

def Cumple (s : Sistema) (x : ℕ → ℕ) : Prop := ∀ i, Valida x (s i)

def insertar (s : Sistema) (n : ℕ) (f : Fila) : Sistema :=
  fun i => if i = n then f else s i

theorem inserta {x : ℕ → ℕ} {s : Sistema} (h : Cumple s x) (n : ℕ)
    (f : Fila) (hf : Valida x f) : Cumple (insertar s n f) x := by
  intro i
  unfold insertar
  split
  · exact hf
  · exact h i

inductive Plan where
  | usa (i k : ℕ)
  | dos (a b : Plan)

def combinar (s : Sistema) : Plan → Fila
  | .usa i k => ⟨escala k (s i).pol, (k:ℤ)*(s i).cota⟩
  | .dos a b =>
    let u := combinar s a
    let v := combinar s b
    ⟨suma u.pol v.pol, u.cota + v.cota⟩

theorem combinar_valida {x : ℕ → ℕ} {s : Sistema} (h : Cumple s x) (p : Plan) :
    Valida x (combinar s p) := by
  induction p with
  | usa i k =>
    simp only [Valida,combinar,valor_escala]
    exact Int.mul_le_mul_of_nonneg_left (h i) (Int.natCast_nonneg _)
  | dos a b ha hb =>
    simp only [Valida,combinar,valor_suma]
    exact add_le_add ha hb

def imposible (s : Sistema) (p : Plan) : Bool :=
  let v := combinar s p
  decide (v.cota < 0) && positivo v.pol

theorem refutar {s : Sistema} (p : Plan) (ok : imposible s p = true)
    {x : ℕ → ℕ} (h : Cumple s x) : False := by
  have hv := combinar_valida h p
  simp only [imposible, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact (not_lt.mpr (le_trans (valor_positivo x _ ok.2) hv)) ok.1

/-- Un monomio se coloca en su posición de un árbol de profundidad nueve.
Solo importa la igualdad de los valores para los dos casos de la bifurcación. -/
def ruta : ℕ → ℕ → Pol → Pol
  | 0, _, p => p
  | d+1, j, p => if j % 2 = 0 then par (ruta d (j / 2) p) z else par z (ruta d (j / 2) p)

theorem valor_ruta (x : ℕ → ℕ) (d j : ℕ) (p : Pol) :
    valor x (ruta d j p) = valor x p := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [ruta]
    split <;> simp [valor,ih]

theorem partir {s : Sistema} {x : ℕ → ℕ} (h : Cumple s x) (n j k : ℕ)
    (l : Cumple (insertar s n ⟨ruta 9 j (mon j 1),k⟩) x → False)
    (r : Cumple (insertar s n ⟨ruta 9 j (mon j (-1)),-(k:ℤ)-1⟩) x → False) : False := by
  by_cases hj : x j ≤ k
  · apply l
    apply inserta h
    simp [Valida,valor_ruta,valor,hj]
  · apply r
    apply inserta h
    simp only [Valida,valor_ruta,valor,neg_one_mul]
    omega
end Auditoria112.Cert
