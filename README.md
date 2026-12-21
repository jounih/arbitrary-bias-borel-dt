# Random subsums have at most one exceptional bias

**Differential independence for arbitrary summable lengths**, by Jouni Helminen.

Fix an infinite summable sequence of positive real numbers and keep each term independently
with probability p. The paper proves that, as p varies over (0, 1) excluding 1/2, all complex
translates of the Laplace transforms of these random subsums are jointly differentially
independent. No spacing, arithmetic or regularity assumption is made on the lengths.

## Contents

- `main.tex`, `main.pdf`: the paper.
- `lean/ArbitraryBiasCore1351.lean`: a standalone Lean 4 file (no Mathlib) that checks elementary
  finite inequalities and counting steps used in the argument. **It does not formalize the
  theorems of the paper.** Compile with `lean -DwarningAsError=true lean/ArbitraryBiasCore1351.lean`.

AI tools assisted with exploration, proof development, checking and manuscript preparation.
