# Relative chains: functions that vanish on a subrule

## Original goal
For a subrule `U` of a rule of points `V`, study `Z[V] / Z[U]`: cohomology with supports, excision, gluing over finite covers, transfer for finite coverings, and the statement that classes vanishing locally vanish.

## What the rewrite does
A relative cochain is a function of strings of points of `V` which is zero when the points lie in `U`. The quotient `0 -> Z[U] -> Z[V] -> Z[V]/Z[U] -> 0` is checked value by value on free abelian groups. Excision is an equality of free groups: the points added on one side are exactly those added on the other. Gluing over a finite cover is an induction on the number of opens with the two-open Mayer-Vietoris chase written on classes. The transfer is a finite sum over the orderings of the sheets.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| `relFreeAb.shortExact` as a pair of a condition and exactness | `IsShortExact` |
| derived functor long exact sequences | `LongExactSeq` of cochain groups |
| transfer with the number of sheets acting on a map | `Fintype.card` times the map (`exists_transfer_map`) |

Open sorries in this file: none. It rests on sorries in the imported files (long exact sequences, `H.sigma_bijective`).

## Sources
- Mayer-Vietoris and excision: A. Hatcher, Algebraic Topology, sections 2.1, 2.2 and 3.1, https://pi.math.cornell.edu/~hatcher/AT/ATpage.html (cited from memory).
- Cech to cohomology: Stacks Project, tag 01ES, https://stacks.math.columbia.edu/tag/01ES (cited from memory).
- Transfer for finite coverings: Hatcher, section 3.G (cited from memory).
