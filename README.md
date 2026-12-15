# A dot product criterion for weakly octahedral line sets

## Original statement

Let $S$ be any set of lines through the origin in $\mathbb R^3$. The set $S$ is weakly octahedral if and only if for every three lines in $S$ and all nonzero vectors $x,y,z$ spanning them, $$\langle x,y\rangle\langle x,z\rangle\langle y,z\rangle\ge 0.$$

## Source or original work

Jonathan A. Noel gives this criterion as a lemma in Open Problem Garden and calls it an equivalent definition in both postings.

## Definitions and assumptions

A line set is octahedral if all its lines meet the same two opposite closed faces of some regular octahedron centered at the origin. It is weakly octahedral if every three-element subset is octahedral. The brackets denote the Euclidean dot product. Repetitions in the product test are allowed.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Partitioning the Projective Plane

https://web.archive.org/web/20260608135427id_/https://www.openproblemgarden.org/op/partitioning_the_projective_plane

File SHA-256: 73ebb0de5305c6f672a0e40a5e08103cf91cc999e0bbd7031bda3eb6d54cdbf2

Open Problem Garden, node 56328, Discussion, equivalent definition and Lemma

There is an equivalent definition of the "weakly octahedral" condition which may be useful.

A subset $ S $ of the projective plane is weakly octahedral if for any three lines in $ S $ and any three vectors $ x, y $ and $ z $ which span these lines, we have $$\langle x,y\rangle \cdot\langle x,z\rangle \cdot\langle y,z\rangle \geq 0$$ where $ \langle\cdot,\cdot\rangle $ is the standard (dot) inner product on $ \mathbb{R}^3 $.
