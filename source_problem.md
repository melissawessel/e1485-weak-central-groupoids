# Problem 02 · Finite orders for E1485

Let M be a finite nonempty set with a binary operation satisfying x = (y ⋆ x) ⋆ (x ⋆ (z ⋆ y)) for all x, y, z in M. Must its order be a square or twice a square?

The [Equational Theories Project paper, p. 8](https://teorth.github.io/equational_theories/paper.pdf#page=8) poses the order question. [Chapter 12 of the blueprint](https://teorth.github.io/equational_theories/blueprint/weak-central-groupoids-chapter.html) gives the graph interpretation and the dual identity. [Bruno Le Floch’s 5 November 2024 comment at 07:15](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/1485.html#:~:text=Here%20is%20another%20conjecture) asks about uniform fibers.

The formal statement `E1485.order_fin` covers the forward implication for every positive order. The equivalence `E1485.order_iff` supplies the converse. The paper's separate appendix is not needed to prove either theorem.
