# Teorema #595 de MILO — Reducción Global Exacta por $g_z^2$ en $c = 2$ con $q$ Central (`identidad_reducida_gz_c2`)

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Sección `8.10`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `CuadradosMagicos3x3.Nivel3.identidad_reducida_gz_c2`  
**Fuente en el proyecto:** `FORMAL_N3/AuditoriaSeccion8_10.lean` (líneas 121–145)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #595

Sean $g_z, P, F, Q, S, \tilde{u}, B_1, \tilde{M}, \tilde{z}_0, I, \tilde{A}_1, \eta, s_d \in \mathbb{Z}$ con $g_z \neq 0$. Si se cumple la identidad global factorizada

$$P^2\bigl((g_z \tilde{M})^2 - F^4 Q (g_z \tilde{z}_0)^2\bigr) = F^2 (g_z \tilde{A}_1)\bigl(\eta S (g_z \tilde{A}_1) + 2 F (g_z \tilde{z}_0) \tilde{u} B_1 + 4 s_d (g_z \tilde{M})(g_z \tilde{z}_0) I\bigr),$$

entonces se satisface la identidad reducida al dividir por $g_z^2$:

$$P^2(\tilde{M}^2 - F^4 Q \tilde{z}_0^2) = F^2 \tilde{A}_1(\eta S \tilde{A}_1 + 2 F \tilde{z}_0 \tilde{u} B_1 + 4 s_d g_z \tilde{M} \tilde{z}_0 I).$$

### Motores estructurales certificados en este paquete

1. **Motor 1 (`equivalencia_bicondicional_gz_c2`):** Demuestra la equivalencia sin pérdida entre la identidad completa y la reducida para todo $g_z \neq 0$.
2. **Motor 2 (`generalizacion_dominio_integro_595`):** Extiende el resultado a cualquier dominio íntegro conmutativo $R$ (incluidos $\mathbb{Z}[i]$ y cuerpos finitos).
3. **Motor 3 (`congruencia_mod_gz_y_divisibilidades_595`):** Deriva la eliminación del término cruzado módulo $g_z$, las divisibilidades por $F^2$ y $\tilde{A}_1$, y la implicación $\gcd(F^2, P^2) = 1 \implies F^2 \mid \tilde{M}^2$.
4. **Motor 4 (`puente_desde_sistema_c2_a_reducida_595`):** Conecta directamente las ecuaciones brutas de $c = 2$ ($P^2 K_A = F^2(\dots)$ y $A_1 K_A = (w_0 m)^2 - F^4 Q z_0^2$) con la identidad reducida.
5. **Motor 5 (`necesidad_hipotesis_gz_ne_zero_595`):** Certifica el contraejemplo exacto en $g_z = 0$ ($0 = 0$ frente a $3 \neq 0$) y un testigo entero estrictamente positivo con $g_z = 3$ ($1755 = 3^2 \cdot 195$, término cruzado $168 \neq 0$).

### Delimitación honesta del alcance

El Teorema `#595` certifica incondicionalmente la reducción global exacta por $g_z^2$ en el régimen $c = 2$ con $q$ central (Sección `8.10`). No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #595

For any integers $g_z, P, F, Q, S, \tilde{u}, B_1, \tilde{M}, \tilde{z}_0, I, \tilde{A}_1, \eta, s_d \in \mathbb{Z}$ with $g_z \neq 0$, cancelling the exact factor $g_z^2$ from the global coupled $c = 2$ identity yields the reduced identity isolating a single linear factor $g_z$ in the cross-term $4 s_d g_z \tilde{M} \tilde{z}_0 I$.

### Highlights and Certified Structural Engines

- **Lossless equivalence & integral domains:** Establishes the biconditional equivalence for $g_z \neq 0$ and generalizes it to any commutative integral domain $R$.
- **Modulo-$g_z$ elimination & divisibility cascade:** Proves that the cross-term vanishes modulo $g_z$, that $F^2$ and $\tilde{A}_1$ divide $P^2(\tilde{M}^2 - F^4 Q \tilde{z}_0^2)$, and that $\gcd(F^2, P^2) = 1 \implies F^2 \mid \tilde{M}^2$.
- **Direct $c = 2$ bridge & sharpness:** Derives the reduced identity from the raw $c = 2$ equations, proves $g_z \neq 0$ is strictly necessary via an explicit $g_z = 0$ counterexample, and exhibits a strictly positive witness at $g_z = 3$ ($1755 = 9 \cdot 195$).
- **Honest scope:** Certifies an exact structural reduction in $c = 2$ (Section `8.10`); does not by itself close all of $N_3$ or $9/9$ for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_595.pdf` / `Articulo_Cientifico_Teorema_595.tex`
2. `Demostracion_Completa_Teorema_595.pdf` / `Demostracion_Completa_Teorema_595.tex`
3. `README.md`
4. `Teorema595IdentidadReducidaGzC2.lean` (extracto fiel y autocontenido del Teorema `#595`)
5. `Teorema595IdentidadReducidaGzC2Verificado.lean` (Motores 1–5 + `teorema_595_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
