> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# odd-edge-color-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the exact parity laws, Kano-Maezawa-Ozeki bipartite balance, least-odd-integer minimum-order theorem, and `Q(C_r, m)` structural invariants from:

- Boram Park, *"Odd edge colorings under connectivity and degree conditions"*, `arXiv:2612.44869v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the core parity, degree, order, handshaking, and extremal-parameter theorems with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- Local odd 3-edge-coloring degree parity (`activeColors_parity`, `even_pos_uses_two_colors`, `odd_uses_one_or_three_colors`).
- `Q(C_r, m)` family (replacing each edge of `C_r` with `K_{2m+2} - e`): closed-form order `r * (2m + 1)` (`q_order_eq`), odd-order iff (`q_order_odd_iff`), exact handshaking lemma (`q_handshaking`), minimum degree `2m + 1 <= 4m` (`q_min_degree_le_hub`), and degree parities (`q_degree_parities`).
- Theorem 1.6 parameter specification: `leastOddGe_spec`, `thm_minimum_params` (for all `k >= 4`), and witness table `small_k_minimum_table` (`k = 4..11`).
- KMO Theorem 1.3 bipartite balance (`kmo_bipartite_balanced`) and odd-order handshaking existence of an even-degree vertex (`odd_order_has_even_vertex`).

It does not formalize the graph-theoretic `S$-join / fragment-induction proofs that `odd(G) = 4` or uniqueness up to isomorphism.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false OddEdgeColorCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`OddEdgeColorCore.*`) | Axioms |
| --- | --- |
| `q_order_eq` | none (`0` axioms) |
| `small_k_minimum_table` | none (`0` axioms) |
| `activeColors_parity` | `[propext, Classical.choice, Quot.sound]` |
| `even_pos_uses_two_colors` | `[propext, Classical.choice, Quot.sound]` |
| `odd_uses_one_or_three_colors` | `[propext, Classical.choice, Quot.sound]` |
| `q_order_odd_iff` | `[propext, Classical.choice, Quot.sound]` |
| `q_handshaking` | `[propext, Classical.choice, Quot.sound]` |
| `q_min_degree_le_hub` | `[propext, Classical.choice, Quot.sound]` |
| `q_degree_parities` | `[propext, Classical.choice, Quot.sound]` |
| `leastOddGe_spec` | `[propext, Classical.choice, Quot.sound]` |
| `thm_minimum_params` | `[propext, Classical.choice, Quot.sound]` |
| `kmo_bipartite_balanced` | `[propext, Classical.choice, Quot.sound]` |
| `odd_order_has_even_vertex` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OddEdgeColorCore.lean
sha256sum -c SHA256SUMS.txt
```
