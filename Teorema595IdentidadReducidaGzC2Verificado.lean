import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Teorema595IdentidadReducidaGzC2

namespace MILO.Teorema595

open CuadradosMagicos3x3.Nivel3

/-!
# Teorema #595 de MILO (`identidad_reducida_gz_c2`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor de
`identidad_reducida_gz_c2` (`FORMAL_N3/AuditoriaSeccion8_10.lean`, líneas 121–145, Sección `8.10`):

1. `equivalencia_bicondicional_gz_c2`: equivalencia sin pérdida `hfull ↔ hred` para `gz ≠ 0`.
2. `generalizacion_dominio_integro_595`: extensión universal a todo dominio íntegro conmutativo `R`.
3. `congruencia_mod_gz_y_divisibilidades_595`: consecuencias aritméticas de la identidad reducida
   (anulación del término cruzado módulo `gz`, divisibilidades por `F^2` y `A1t`, y `F^2 ∣ Mt^2`
   cuando `IsCoprime (F^2) (P^2)`).
4. `puente_desde_sistema_c2_a_reducida_595`: derivación directa desde las dos ecuaciones brutas
   de `c = 2` (`A1 * KA = w0m^2 - F^4 * Q * z0^2` y `P^2 * KA = F^2 * (...)`) tras factorizar
   `gz` en `A1, z0, w0m`.
5. `necesidad_hipotesis_gz_ne_zero_595`: contraejemplo exacto en `gz = 0` (`hfull` cierto `0 = 0`,
   `hred` falso `3 ≠ 0`) y testigo positivo completo con `gz = 3` (`1755 = 9 * 195`).
-/

/-! ### Motor 1: Equivalencia bicondicional sin pérdida para `gz ≠ 0` -/

theorem equivalencia_bicondicional_gz_c2
    (gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ)
    (hgz : gz ≠ 0) :
    (P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
      F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
        + 4 * sd * (gz * Mt) * (gz * z0t) * I)) ↔
    (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
      F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)) := by
  constructor
  · exact identidad_reducida_gz_c2 gz P F Q S ut B1 Mt z0t I A1t eta sd hgz
  · intro hred
    calc
      P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2)
          = gz ^ 2 * (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2)) := by ring
      _ = gz ^ 2 * (F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1
            + 4 * sd * gz * Mt * z0t * I)) := by rw [hred]
      _ = F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
            + 4 * sd * (gz * Mt) * (gz * z0t) * I) := by ring

/-! ### Motor 2: Generalización universal a cualquier dominio íntegro conmutativo `R` -/

theorem generalizacion_dominio_integro_595
    {R : Type*} [CommRing R] [IsDomain R]
    (gz P F Q S ut B1 Mt z0t I A1t eta sd : R)
    (hgz : gz ≠ 0)
    (hfull : P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
      F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
        + 4 * sd * (gz * Mt) * (gz * z0t) * I)) :
    P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
      F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I) := by
  have hgz2 : gz ^ 2 ≠ 0 := pow_ne_zero 2 hgz
  apply mul_left_cancel₀ hgz2
  calc
    gz ^ 2 * (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2))
        = P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) := by ring
    _ = F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
          + 4 * sd * (gz * Mt) * (gz * z0t) * I) := hfull
    _ = gz ^ 2 * (F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1
          + 4 * sd * gz * Mt * z0t * I)) := by ring

/-! ### Motor 3: Eliminación módulo `gz` y divisibilidades derivadas -/

theorem congruencia_mod_gz_y_divisibilidades_595
    (gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ)
    (hred : P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
      F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)) :
    (gz ∣ P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) -
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1)) ∧
    (F ^ 2 ∣ P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2)) ∧
    (A1t ∣ P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2)) ∧
    (IsCoprime (F ^ 2) (P ^ 2) → F ^ 2 ∣ Mt ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨4 * F ^ 2 * A1t * sd * Mt * z0t * I, ?_⟩
    rw [hred]; ring
  · refine ⟨A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I), ?_⟩
    rw [hred]; ring
  · refine ⟨F ^ 2 * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I), ?_⟩
    rw [hred]; ring
  · intro hcop
    have hF2_lhs : F ^ 2 ∣ P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) := by
      refine ⟨A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I), ?_⟩
      rw [hred]; ring
    have hF2_diff : F ^ 2 ∣ Mt ^ 2 - F ^ 4 * Q * z0t ^ 2 :=
      hcop.dvd_of_dvd_mul_left hF2_lhs
    rcases hF2_diff with ⟨k, hk⟩
    refine ⟨k + F ^ 2 * Q * z0t ^ 2, ?_⟩
    linarith [show F ^ 4 * Q * z0t ^ 2 = F ^ 2 * (F ^ 2 * Q * z0t ^ 2) by ring]

/-! ### Motor 4: Puente directo desde las ecuaciones brutas de `c = 2` -/

theorem puente_desde_sistema_c2_a_reducida_595
    (gz P F Q S ut B1 w0m z0 I A1 KA Mt z0t A1t eta sd : ℤ)
    (hgz : gz ≠ 0)
    (hw0m : w0m = gz * Mt)
    (hz0 : z0 = gz * z0t)
    (hA1 : A1 = gz * A1t)
    (hKA_eq : P ^ 2 * KA = F ^ 2 * (eta * S * A1 + 2 * F * z0 * ut * B1 + 4 * sd * w0m * z0 * I))
    (hprod : A1 * KA = w0m ^ 2 - F ^ 4 * Q * z0 ^ 2) :
    P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
      F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I) := by
  have hfull : P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
      F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
        + 4 * sd * (gz * Mt) * (gz * z0t) * I) := by
    rw [← hw0m, ← hz0, ← hA1, ← hprod]
    calc
      P ^ 2 * (A1 * KA) = A1 * (P ^ 2 * KA) := by ring
      _ = A1 * (F ^ 2 * (eta * S * A1 + 2 * F * z0 * ut * B1 + 4 * sd * w0m * z0 * I)) := by rw [hKA_eq]
      _ = F ^ 2 * A1 * (eta * S * A1 + 2 * F * z0 * ut * B1 + 4 * sd * w0m * z0 * I) := by ring
  exact identidad_reducida_gz_c2 gz P F Q S ut B1 Mt z0t I A1t eta sd hgz hfull

/-! ### Motor 5: Necesidad de `gz ≠ 0` y testigo entero positivo no trivial -/

theorem necesidad_hipotesis_gz_ne_zero_595 :
    (∃ P F Q S ut B1 Mt z0t I A1t eta sd : ℤ,
      P ^ 2 * (((0 : ℤ) * Mt) ^ 2 - F ^ 4 * Q * ((0 : ℤ) * z0t) ^ 2) =
        F ^ 2 * ((0 : ℤ) * A1t) * (eta * S * ((0 : ℤ) * A1t) + 2 * F * ((0 : ℤ) * z0t) * ut * B1
          + 4 * sd * ((0 : ℤ) * Mt) * ((0 : ℤ) * z0t) * I) ∧
      P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) ≠
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * (0 : ℤ) * Mt * z0t * I)) ∧
    (∃ gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ,
      gz ≠ 0 ∧ 4 * sd * gz * Mt * z0t * I ≠ 0 ∧
      P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
        F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
          + 4 * sd * (gz * Mt) * (gz * z0t) * I) ∧
      P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)) := by
  refine ⟨⟨1, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, by norm_num, by norm_num⟩,
          ⟨3, 1, 1, 1, 25, 1, 1, 14, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### Teorema Maestro del paquete #595 -/

theorem teorema_595_maestro :
    (∀ gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ, gz ≠ 0 →
      ((P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
        F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
          + 4 * sd * (gz * Mt) * (gz * z0t) * I)) ↔
      (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)))) ∧
    (∀ gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ,
      P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I) →
      gz ∣ P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) -
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1)) ∧
    (∃ gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ,
      gz ≠ 0 ∧ 4 * sd * gz * Mt * z0t * I ≠ 0 ∧
      P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
        F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
          + 4 * sd * (gz * Mt) * (gz * z0t) * I) ∧
      P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
        F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)) :=
  ⟨equivalencia_bicondicional_gz_c2,
   fun gz P F Q S ut B1 Mt z0t I A1t eta sd hred =>
     (congruencia_mod_gz_y_divisibilidades_595 gz P F Q S ut B1 Mt z0t I A1t eta sd hred).1,
   necesidad_hipotesis_gz_ne_zero_595.2⟩

#print axioms identidad_reducida_gz_c2
#print axioms equivalencia_bicondicional_gz_c2
#print axioms generalizacion_dominio_integro_595
#print axioms congruencia_mod_gz_y_divisibilidades_595
#print axioms puente_desde_sistema_c2_a_reducida_595
#print axioms necesidad_hipotesis_gz_ne_zero_595
#print axioms teorema_595_maestro

end MILO.Teorema595
