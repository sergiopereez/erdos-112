import ComprobarSeis
import FichasCuatro
namespace Auditoria112
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
abbrev J := Fin 25
def col4 (a : J) (i : I) := bit (letra4 a.val) i
def tipo4 (k : Fin 4) (i j : I) := bit (fila4 k i) j
def forma4 (a b c d e : J) (i j : I) := col4 (cinco a b c d e j) i
def indice4 (n : ℕ) : Fin 4 := ⟨n / 5^10 % 4, Nat.mod_lt _ (by decide)⟩
def aux4 (a b c d e : J) := ficha4 ((((a.val*25+b.val)*25+c.val)*25+d.val)*25+e.val)
def junta (H : Tabla) (i j : I) : ℕ :=
  (H i 0 && H j 0).toNat + (H i 1 && H j 1).toNat + (H i 2 && H j 2).toNat +
  (H i 3 && H j 3).toNat + (H i 4 && H j 4).toNat
abbrev cruces (H : Tabla) : Prop := ∀ i j : I, i < j → junta H i j ≤ 2
abbrev valida4 (H : Tabla) (n : ℕ) : Prop :=
  inyectiva (dig n 0) ∧ inyectiva (dig n 5) ∧
  ∀ i j, H (dig n 0 i) (dig n 5 j) = tipo4 (indice4 n) i j
abbrev posible4 (a b c d e : J) : Prop :=
  energia (forma4 a b c d e) = 2 →
  cruces (forma4 a b c d e) → cruces (fun i j => forma4 a b c d e j i) →
  valida4 (forma4 a b c d e) (aux4 a b c d e)
abbrev caso4 (a : J) : Prop :=
  a.val < 10 → ∀ b : J, 10 ≤ b.val → b.val < 20 →
    ∀ c : J, b ≤ c → c.val < 20 → ∀ d : J, c ≤ d → d.val < 20 →
    ∀ e : J, 20 ≤ e.val → posible4 a b c d e
def capa (a : J) : ℕ := if a.val < 10 then 2 else if a.val < 20 then 3 else 4

theorem columnas4 : ∀ a b c d e : Bool,
    2 ≤ a.toNat+b.toNat+c.toNat+d.toNat+e.toNat →
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat ≤ 4 →
    ∃ k : J, capa k = a.toNat+b.toNat+c.toNat+d.toNat+e.toNat ∧
      ∀ i : I, cinco a b c d e i = col4 k i := by decide +kernel

theorem todas4 : ∀ a : J, caso4 a := by decide +kernel
end Auditoria112
#print axioms Auditoria112.todas4
#print axioms Auditoria112.columnas4
