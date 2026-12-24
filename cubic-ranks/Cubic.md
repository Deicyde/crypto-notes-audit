# Note 195 · Unweighted adjacency rank already fails to be local in degree three

For **every prime** $p$ there are two sequences of finite simple bipartite graphs with the same local limit and different limiting adjacency ranks over $\mathbb F_p$, normalized by the number of vertices. Every graph is cubic and remains connected after deleting any two vertices. The two graphs at each stage can have equal order and exactly equal histograms of all rooted balls through a radius tending to infinity. For one prime at a time, both sequences can be towers of regular covers of a common finite graph.

Degree three is sharp. At maximum degree two the normalized rank is a local quantity over every field. A [second argument](AllPrimes.md) makes a single pair of sequences work in every positive characteristic simultaneously, without the tower assertion.

The [paper's Corollary 6.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/consequences.tex#L13-L23) and [Lean's two graph statements](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L51-L61) give unweighted graphs for characteristic two and graphs with integer edge weights for all primes, with a bounded degree. The argument here removes the weights, attains the smallest possible degree and guarantees connectivity. It strengthens the conclusion. It provides no counterexample to either statement.

## 1. Start with the matrix, before forming a graph

Apply [Theorem 1.2](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Statements.lean#L22-L31) over $\mathbb F_p$. It gives a finite matrix over the group algebra of a finitely generated free group $H$ and two descending residual chains of normal subgroups with $p$-power indices. Along the two chains its normalized nullity tends to $L\ge1$ and to zero. We use the infinite free group of the [explicit construction](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L7-L19). The [change of field](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L118-L125) is taken before the graph construction. In particular $L$ here includes the multiplier from writing extension-field coordinates in a prime-field basis.

On $n=[H:N]$ sheets the [equations](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Approximation.lean#L19-L32) have the form
$$
\sum_{j,\gamma} c_{ij\gamma}\, x_{j,g\gamma}=0
\qquad (g\in H/N).
$$
Write $\kappa$ for the dimension of this kernel divided by $n$. Replace every coefficient by that many occurrences, using the integer representative between zero and $p-1$. Use fixed ordered lists of terms. Even if two terms land on the same variable in a finite quotient, keep them separate. This matters both for simplicity of the graph and for the behavior of its balls.

## 2. Equations with exactly three slots

All new equations say that the three entries sum to zero. Slots in this intermediate system can repeat. Introduce a reference variable $z_g$ at each sheet and impose
$$
z_g+z_g+z_g=0,\qquad z_g+z_{gs}+z_{gs}=0
$$
for every $g$ and each free generator $s$ in the second equation. In characteristic three the second equation forces equality along each generator. In other characteristics the first forces zero. Hence all references have a common value $z$, with $3z=0$.

Read a variable $x$ as representing the difference $x-z$. In these coordinates every triple still sums to zero. Give every original variable at sheet $g$ a fresh partner $x'$ and impose $x+x'+z_g=0$. This ensures that every variable occurs and is connected to the reference system. It does not restrict $x$.

Process each nonempty equation at sheet $g$. Start with its first term as accumulator $a$. For each next term $x$, use fresh variables $u,v$ and the two equations
$$
a+x+u=0,\qquad u+z_g+v=0.
$$
Replace the accumulator by $v$. Its represented value is the sum of the previous represented value and $x-z$. Finally impose $a+z_g+z_g=0$ on the final accumulator. Empty equations can be discarded.

Let $E$ be the number of triples per sheet. It is positive and independent of the quotient. The incidence graph of the triples and their variables is connected because the references are linked along the generators, every original variable is linked to a reference, and each accumulator step attaches to them. Each solution of the original system, together with a choice of $z$ satisfying $3z=0$, determines exactly one solution of this system. Its dimension is
$$
n\kappa+\delta_p,\qquad \delta_p=\mathbf 1_{\{p=3\}} .
$$

## 3. Make the graph cubic without weights or parallel edges

Triplicate each triple. Replace each occurrence in each triplicate by its own variable, called a port. For a variable with $m\ge1$ original slots there are now $3m$ ports. Order the slots by equation type and position within the equation, then by replica. This can be done uniformly over the sheets. A slot using offset $\gamma$ comes to sheet $g$ from the unique sheet $g\gamma^{-1}$.

Use the following auxiliary multigraph $T_m$. Take a cycle on $2m$ vertices and add the matching of opposite vertices. At $m=1$ take two vertices joined by three edges. Assign the $3m$ ports bijectively to its edges. At each vertex $v$ of this multigraph introduce two fresh variables $a_v,b_v$. For its three incident edges $e$ impose three separate equations
$$
x_e+a_v+b_v=0,
$$
one for each incident port $x_e$. This forces the three ports to be equal. Conversely when all ports have the same value, $a_v$ can be chosen freely and $b_v$ is then determined. Connectivity of $T_m$ forces a single value on all the ports of the original variable.

Take the simple bipartite incidence graph of this final system, with a vertex for every equation and every variable. Each equation has three **distinct** variables, each port occurs in one replicated equation and two equality equations, and each auxiliary occurs three times. There are no parallel edges even for $T_1$. That multigraph merely indexes distinct new vertices.

There are $9En$ ports, $6En$ vertices across the auxiliary multigraphs and $12En$ auxiliary variables. The number of equations is $3En+18En=21En$, equal to the number of variables. The biadjacency matrix has kernel dimension $6En+n\kappa+\delta_p$. The full adjacency matrix has twice the rank of this square biadjacency matrix, by its two off-diagonal blocks. On a graph with $42En$ vertices its normalized rank is exactly
$$
\boxed{\rho_p=\frac57-\frac{\kappa}{21E}-\frac{\delta_p}{21En}.}
\tag{1}
$$
In particular the two limits differ by $L/(21E)>0$. The one extra degree of freedom in characteristic three is harmless in the limit.

## 4. Connectivity after deleting two vertices

Every $T_m$ stays connected after deletion of any two edges. A nontrivial cut crosses the cycle at least twice. If it crosses exactly twice the smaller side is a cyclic interval of length at most $m$ and some matching edge leaves it. This also holds directly at $m=1$. Deleting a single vertex of $T_m$ leaves a connected graph by the cycle.

Consider any deletion of at most two vertices of the final bipartite graph. In each variable's construction the two auxiliaries at a vertex $v$ link all surviving incident equality equations as long as either auxiliary survives.

* If both auxiliaries at the same $v$ are deleted, no other deletion occurs. The construction remains connected via $T_m-v$, and every equality equation at $v$ still joins it through its own port and the opposite endpoint.
* Otherwise each vertex of $T_m$ retains an auxiliary and at least one incident equality equation. A deleted port or equality equation can interrupt at most one multigraph edge. By the two-edge property, all remaining auxiliaries and equality equations of that variable form one connected part together with their attached ports. A surviving port can be detached from this part only if **both** its incident equality equations are deleted. At most one port is then detached anywhere.

For each original triple at least one replica remains with all three ports attached to their respective parts. A deleted external equation or port spoils only one replica. Detaching one surviving port requires both deletions and spoils only its own replica. The connected intermediate incidence graph now connects all variable parts. Every remaining replica has at least one surviving attached port, even in the detached case, and a detached port reaches the rest via its replica. This proves 3-vertex-connectivity.

## 5. Exact local matching and regular towers

The construction uses a fixed finite list of vertex types per sheet and a fixed group offset on each adjacency, inverted in the reverse direction. This holds even for the equality constructions because the port order was chosen from the template. The graph using sheets $H$ is connected and the finite graphs are its quotients by left translation by $N$. Natural projections between levels are coverings. The action of the relevant quotient of normal subgroups by left translation is transitive on each fiber, so the covers are regular, including the composite to the one-sheet graph.

For fixed radius $r$ the offsets of paths of length at most $r+1$ from each vertex type form a finite list. Comparisons of two such offsets involve only finitely many group elements. Eventually every nonidentity comparison stays nonidentity in both chains by descent and trivial intersection. The extra step checks all adjacencies in the induced ball, including between boundary vertices. Consequently every lift of each type has exactly its infinite-graph rooted ball, and each type has frequency $1/(42E)$ on both sides. This verifies the [local limit definition](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/lean/Lueck/Definitions/Graphs.lean#L17-L47) even if the two bipartition colors are retained.

We can match the graph orders as well. Prepend $H$ and refine both chains through every index $p^k$. Between successive subgroups $N'\le N$ the kernel $N/N'$ is normal in the finite $p$-group $H/N'$. If nontrivial it meets the center nontrivially, by counting conjugacy orbits in the kernel modulo $p$. Choose a central subgroup of order $p$ there and repeat in the quotient. Pulling back gives the desired refinement by subgroups normal in $H$. The indices tend to infinity because $H$ is infinite and the chain is residual. [Monotonicity](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000195-lueck-approximation-fails/tex/proof.tex#L37-L45) squeezes all intermediate normalized nullities to the same respective limits. At equal indices the matching frequencies give matching **counts**.

## 6. Why degree two cannot suffice

In a finite simple graph of maximum degree two every component is a path, cycle or isolated vertex. The kernel of its adjacency matrix has dimension at most two per component over every field. Along a path or cycle each next value is the negative of the preceding value two positions back, and an isolated vertex contributes one. For any $K$, contributions from components of size at most $K$ to the normalized nullity are determined by the radius-$K$ rooted ball distribution. An observer sees the whole of any such component and can assign each vertex its component nullity divided by its size. Every larger component has at least $K+1$ vertices and their combined contribution is at most $2/(K+1)$. Thus the local limit determines the rank limit.

## Reproduction

Run **python3 -B cubic.py** and compare [cubic.log](cubic.log). The [finite checks](cubic.py) construct the actual adjacency rows, perform modular elimination, test repeated slots, empty constraints and unused variables, and exhaust all one- and two-edge deletions of the nine smallest $T_m$. The [companion](AllPrimes.md) gives finite 3-connectivity and ball checks. The general results are written proofs using the upstream matrix theorem. No Lean formalization of this extension is claimed.
