import Fichas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace Auditoria112
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
abbrev I := Fin 5
abbrev L := Fin 10
abbrev Tabla := I → I → Bool
def bit (m : ℕ) (i : I) := m / (2 ^ i.val) % 2 == 1
def tipo (k : Fin 6) (i j : I) := bit (fila k i) j
def cinco {α : Type} (a b c d e : α) (j : I) : α :=
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else
  if j.val = 3 then d else e
def col (a : L) (i : I) := bit (letra a.val) i
def forma (a b c d e : L) (i j : I) := col (cinco a b c d e j) i
def coste (H : Tabla) (i : I) : ℤ :=
  (((H i 0).toNat + (H i 1).toNat + (H i 2).toNat + (H i 3).toNat + (H i 4).toNat : ℕ) : ℤ) - 3
def energia (H : Tabla) : ℤ :=
  (coste H 0)^2 + (coste H 1)^2 + (coste H 2)^2 + (coste H 3)^2 + (coste H 4)^2
def dig (n offset : ℕ) (i : I) : I :=
  ⟨n / 5^(offset+i.val) % 5, Nat.mod_lt _ (by decide)⟩
def indice (n : ℕ) : Fin 6 := ⟨n / 5^10 % 6, Nat.mod_lt _ (by decide)⟩
def aux (a b c d e : L) := ficha (10000*a.val+1000*b.val+100*c.val+10*d.val+e.val)
abbrev inyectiva (p : I → I) : Prop := ∀ i j, p i = p j → i = j
abbrev valida (H : Tabla) (n : ℕ) : Prop :=
  inyectiva (dig n 0) ∧ inyectiva (dig n 5) ∧
  ∀ i j, H (dig n 0 i) (dig n 5 j) = tipo (indice n) i j
abbrev caso (a : L) : Prop :=
  ∀ b : L, a ≤ b → ∀ c : L, b ≤ c → ∀ d : L, c ≤ d → ∀ e : L, d ≤ e →
    energia (forma a b c d e) ≤ 2 → valida (forma a b c d e) (aux a b c d e)

theorem todas : ∀ a : L, caso a := by decide +kernel

theorem columnas : ∀ a b c d e : Bool,
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat = 3 →
    ∃ k : L, ∀ i : I, cinco a b c d e i = col k i := by decide +kernel

end Auditoria112
#print axioms Auditoria112.todas
#print axioms Auditoria112.columnas
