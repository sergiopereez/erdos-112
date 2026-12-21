import CertTipo1
import CertTipo2
import CertTipo3
import CertTipo4

namespace Auditoria112.Cert

/-- Los cuatro sistemas aritméticos no tienen solución natural.
La correspondencia entre un grafo y el sistema que le corresponde
es un argumento aparte. -/
theorem sinSolucion : ¬ ∃ x : ℕ → ℕ,
    Cumple Tipo1.sistema x ∨ Cumple Tipo2.sistema x ∨
    Cumple Tipo3.sistema x ∨ Cumple Tipo4.sistema x := by
  rintro ⟨x, h | h | h | h⟩
  · exact certificado1 x h
  · exact certificado2 x h
  · exact certificado3 x h
  · exact certificado4 x h

#check certificado1
#check certificado2
#check certificado3
#check certificado4
#check sinSolucion
#print axioms sinSolucion

end Auditoria112.Cert
