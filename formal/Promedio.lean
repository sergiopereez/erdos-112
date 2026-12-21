import Media
import Motor

/-! Certificados lineales de densidad a partir de la desigualdad agregada. -/
namespace K63.Puro
open Finset OGraph K63.Direct
open scoped Classical
variable {V : Type} (D : OGraph V)

def CheckAvg (p K N L a b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ d : Fin (2*p+1),
  let m := N - (1+d.val)
  N ≤ d.val + K →
    a*(2*L-2) + N*b*(N*d.val+4*p*(p+1)) <
    N*a*d.val + N*b*(2*f m+4*m+(2*p+1)*d.val+d.val^2)

theorem advanceAvg {p K N L : ℕ} {f : ℕ → ℕ}
    (hK : Forces p K) (hF : Valid p f) (hN : 0 < N)
    (a b : ℕ) (test : CheckAvg p K N L a b f)
    (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U (p + 1))
    (hcard : U.card = N) : L ≤ D.arcsIn U := by
  have he (v : V) (hv : v ∈ U) :
      a*(2*L-2) + N*b*(N*D.degIn U v+4*p*(p+1)) + 1 ≤
      N*a*D.degIn U v + N*b*(2*D.arcsIn (D.nonIn U v)+4*(D.nonIn U v).card+
        (2*p+1)*D.degIn U v+(D.degIn U v)^2) := by
    obtain ⟨ha,hb,hx,he⟩ := local_bounds ht hn hK hv
    have hd := D.degIn_eq U v
    have t := test ⟨D.degIn U v,by omega⟩ (by dsimp; omega)
    dsimp only at t
    rw [show N-(1+D.degIn U v) = (D.nonIn U v).card by omega] at t
    have hh := Nat.mul_le_mul_left (N*b) (hF D _ ht (hn.nonIn hv))
    linarith only [t,hh]
  have hs := sum_le_sum he
  have hd : (∑ u ∈ U, D.degIn U u) = 2 * D.arcsIn U := D.between_self U
  simp only [sum_add_distrib,← nat_mul_sum,sum_const,smul_eq_mul,hd,hcard] at hs
  have global := global_ineq D p U ht hn
  rw [hcard] at global
  have hg := Nat.mul_le_mul_left (N*b) global
  by_contra! h
  have he' := Nat.mul_le_mul_left (N*a) (show 2*D.arcsIn U ≤ 2*L-2 by omega)
  linarith only [hN,hg,he',hs]

end K63.Puro
#print axioms K63.Puro.advanceAvg
