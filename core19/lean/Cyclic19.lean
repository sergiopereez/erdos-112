import PisoBajo
import Inversion

/-! A cyclic spanning graph on the 19 non-neighbours. -/
namespace K63.Puro.Red31.Core19
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
abbrev I := Fin 19
def R (i j : I) : Bool :=
  let d := (j.val+19-i.val)%19
  d == 1 || d == 7 || d == 11
def X (i j : I) : Bool := R i j || (i == 11 && j == 8)
def opt (i j : I) : Bool := R 0 ⟨((i.val+19-j.val)*10)%19, Nat.mod_lt _ (by decide)⟩
def turn (i : I) : I := ⟨(19-i.val)%19, Nat.mod_lt _ (by decide)⟩
theorem turnInv : ∀ i, turn (turn i) = i := by decide +kernel
theorem turnR : ∀ i j, R (turn i) (turn j) = R j i := by decide +kernel
theorem turnX : ∀ i j, X (turn i) (turn j) = X j i := by decide +kernel

/-- An additional arc is either on the list of 57 or creates a digon or a TT. -/
theorem options : ∀ i j : I, R i j = false → opt i j = false →
    i = j ∨ R j i = true ∨
    ∃ k : I, (R i k = true ∧ R j k = true) ∨ (R k i = true ∧ R k j = true) ∨
      (R i k = true ∧ R k j = true) := by decide +kernel

variable {V : Type} (D : OGraph V)
def Spans (U : Finset V) (f : I → V) : Prop :=
  Function.Injective f ∧ (∀ x, x ∈ U ↔ ∃ i, f i = x)

def ContainsR (U : Finset V) : Prop :=
  ∃ f : I → V, Spans U f ∧ ∀ i j, R i j = true → D.arc (f i) (f j)

def Copy (U : Finset V) (A : I → I → Bool) : Prop :=
  ∃ f : I → V, Spans U f ∧ ∀ i j, D.arc (f i) (f j) ↔ A i j = true

theorem flipCopy {U : Finset V} {A : I → I → Bool}
    (anti : ∀ i j, A (turn i) (turn j) = A j i)
    (h : Copy (Puro.Check20.flip D) U A) : Copy D U A := by
  obtain ⟨f,⟨inj,cov⟩,eq⟩ := h
  refine ⟨fun i => f (turn i),⟨?_,?_⟩,?_⟩
  · intro i j z
    simpa only [turnInv] using congrArg turn (inj z)
  · intro x
    rw [cov]
    refine ⟨?_,fun ⟨i,e⟩ => ⟨turn i,e⟩⟩
    rintro ⟨i, e⟩
    exact ⟨turn i,by change f (turn (turn i)) = x; rw [turnInv,e]⟩
  intro i j
  change (Puro.Check20.flip D).arc (f (turn j)) (f (turn i)) ↔ _
  rw [eq,anti]

theorem available {f : I → V} (ht : ¬ D.HasTT) (hr : ∀ i j, R i j = true → D.arc (f i) (f j))
    {i j : I} (a : D.arc (f i) (f j)) (ne : R i j = false) : opt i j = true := by
  by_contra z
  rcases options i j ne (Bool.eq_false_iff.mpr z) with e | e | ⟨k, e⟩
  · subst j
    exact D.irrefl _ a
  · exact D.asymm _ _ a (hr j i e)
  rcases e with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩
  · exact ht ⟨f i, f j, f k, a, hr j k c, hr i k b⟩
  · exact ht ⟨f k, f i, f j, hr k i b, a, hr k j c⟩
  exact ht ⟨f i, f k, f j, hr i k b, hr k j c, a⟩

theorem contains {U : Finset V} (h : Copy D U R ∨ Copy D U X) : ContainsR D U := by
  rcases h with ⟨f,a,b⟩|⟨f,a,b⟩
  · exact ⟨f,a,fun i j t => (b i j).mpr t⟩
  exact ⟨f,a,fun i j t => (b i j).mpr (by simp [X,t])⟩
end K63.Puro.Red31.Core19
#print axioms K63.Puro.Red31.Core19.available
#print axioms K63.Puro.Red31.Core19.flipCopy
