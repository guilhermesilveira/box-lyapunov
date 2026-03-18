# BoxLyapunov

Lean 4 formalization of **Box Lyapunov Certificates** for discrete-time dynamical systems.

Given a C¹ map $F : \mathbb{R}^n \to \mathbb{R}^n$ with a fixed point $\xi$ and an entrywise Jacobian bound matrix $M \geq 0$ on a box $B$, we construct a **weighted $\ell_\infty$ Lyapunov function** $V_r(x) = \max_i |x_i - \xi_i|/r_i$ that certifies global asymptotic stability inside $B$.

## Theorems formalized

### Theorem A (Box Lyapunov Certificate)

If $F(\xi) = \xi$, $|(\partial F_i / \partial x_j)(x)| \leq M_{ij}$ for all $x \in B$, and $\sum_j M_{ij} r_j \leq \eta \, r_i$ with $\eta < 1$, then:

$$V_r(F(x)) \leq \eta \cdot V_r(x) \quad \text{for all } x \in B.$$

**Corollary:** The box $B$ is forward-invariant under $F$.

The proof uses the **mean value theorem** (`domain_mvt` from Mathlib) to bound $|F_i(x) - \xi_i|$ via the Jacobian bound, then the row-sum condition converts coordinate bounds to a single contraction inequality on $V_r$.

### Theorem C (Perron-Optimal Certificate)

If $M \geq 0$ has Perron eigenpair $(\rho, r^*)$—i.e., $M r^* = \rho \, r^*$ with $r^* > 0$—then:

1. $V_{r^*}(F(x)) \leq \rho \cdot V_{r^*}(x)$ for all $x \in B$ (**Perron certificate**).
2. No weight vector $s$ can achieve a contraction rate better than $\rho$ (**optimality via Collatz–Wielandt**).

The proof is elementary (min-ratio argument), requiring **no Perron–Frobenius theory** from Mathlib.

**New insight from formalization:** The Collatz–Wielandt lower bound holds for *all* vectors $s \in \mathbb{R}^n$, not just positive ones—a mild strengthening of the classical result discovered during the Lean 4 proof.

### WNT Benchmark

A concrete instantiation of Theorem A for the **Weighted Near-Triangular (WNT)** family at parameter $\kappa = 0.6103$, with explicit rational certificate data:

- Box: $[-1, 1] \times [-1/20, 1/20]$
- Jacobian bound: $M = \begin{pmatrix} 9603/10000 & 6238/10000 \\ 1/25 & 1795/10000 \end{pmatrix}$
- Contraction rate: $\eta = 99149/100000 < 1$
- Verified: `norm_num` checks all rational arithmetic

## File structure

| File | Contents | Lines of proof |
|------|----------|----------------|
| `BoxLyapunov/WeightedLinfNorm.lean` | Definition and properties of $V_r$ | ~30 |
| `BoxLyapunov/TheoremA.lean` | Box Lyapunov certificate + forward invariance | ~60 |
| `BoxLyapunov/TheoremC.lean` | Collatz–Wielandt bound + Perron optimality | ~37 |
| `BoxLyapunov/WNTBenchmark.lean` | Concrete WNT certificate at $\kappa = 0.6103$ | ~20 |

## Build

Requires Lean 4 (v4.29.0-rc6) and Mathlib.

```bash
# Install elan (Lean version manager) if not already installed
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh

# Clone and build
git clone https://github.com/guilhermesilveira/box-lyapunov.git
cd box-lyapunov
lake exe cache get    # Download Mathlib cache (~2 GB, takes a few minutes)
lake build            # Should complete with 0 errors, 0 warnings
```

Expected output:
```
Build completed successfully.
```

## Verification status

All theorems are fully proved:

- **0 errors**
- **0 warnings**
- **0 `sorry`**

## Associated paper

This formalization accompanies:

> G. Silveira, *Hidden triangularity, invariant geometry, and convexification
> for planar B2 maps* (2026). [In preparation]

## License

Apache 2.0 — see [LICENSE](LICENSE).
