import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CuadradosMagicos3x3.Nivel3

/-- Extracto fiel del Teorema #595 del Índice Maestro de MILO
    (`FORMAL_N3/AuditoriaSeccion8_10.lean`, líneas 121–145, Sección `8.10`):
    identidad global reducida dividiendo por `g_z^2` en `c = 2` con `q` central. -/
theorem identidad_reducida_gz_c2
    (gz P F Q S ut B1 Mt z0t I A1t eta sd : ℤ)
    (hgz : gz ≠ 0)
    (hfull : P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) =
      F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
        + 4 * sd * (gz * Mt) * (gz * z0t) * I)) :
    P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) =
      F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I) := by
  have hgz2 : gz ^ 2 ≠ 0 := pow_ne_zero 2 hgz
  have hmul : gz ^ 2 * (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) -
      F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)) = 0 := by
    have hl : gz ^ 2 * (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2)) =
        P ^ 2 * ((gz * Mt) ^ 2 - F ^ 4 * Q * (gz * z0t) ^ 2) := by ring
    have hr : gz ^ 2 * (F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1
          + 4 * sd * gz * Mt * z0t * I)) =
        F ^ 2 * (gz * A1t) * (eta * S * (gz * A1t) + 2 * F * (gz * z0t) * ut * B1
          + 4 * sd * (gz * Mt) * (gz * z0t) * I) := by ring
    calc
      gz ^ 2 * (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2) -
          F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I))
          = gz ^ 2 * (P ^ 2 * (Mt ^ 2 - F ^ 4 * Q * z0t ^ 2)) -
            gz ^ 2 * (F ^ 2 * A1t * (eta * S * A1t + 2 * F * z0t * ut * B1 + 4 * sd * gz * Mt * z0t * I)) := by ring
      _ = 0 := by rw [hl, hr, hfull, sub_self]
  have hz := (mul_eq_zero.mp hmul).resolve_left hgz2
  linarith only [hz]

#print axioms identidad_reducida_gz_c2

end CuadradosMagicos3x3.Nivel3
