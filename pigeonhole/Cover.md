# Note 170 · A sharper count of degree-four vertices

Under the [same hypotheses as the planar obstruction](Planar.md), the number of degree-four vertices is at least

$$
\left\lfloor\frac{(n-1)^2}{4}\right\rfloor.
$$

This sharpens the simpler $n^2/54$ estimate. The counting problem below has an exact minimum. Realizing that minimum as a [degree-one board interpretation](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000170-frege-mod-p-pigeonhole/lean/FregeModP/Definitions/Ranks.lean#L40-L72) is a separate question.

## Each crossing has a fixed pair

Keep the normalized labels and equation (1) of [Planar.md](Planar.md#2-how-local-constraints-fit-together). At a graph vertex discard empty labels. A center left without a label is inactive in (1), as an external cell of its star shows. Seeing two disjoint cells requires four nonempty labels by the degree-three argument. We claim there is **one fixed pair of board vertices** contained in the endpoints of *every* such pair of cells seen at this graph vertex.

- With two distinct centers both must occur. One center is impossible.
- With three centers, one occurs twice. Each of the other two is inactive since more than half its star is external, too much for its one label. Thus outside the repeated center’s star each cell present must occur twice. Such a cell is the intersection of the two single centers. Every disjoint pair uses it.
- With four centers split two rows and two columns, all are inactive by the same external count. Each cell present is then at a row-column intersection. A disjoint pair uses all four centers. In a three-one split the three parallel centers are inactive and all cells lie on the fourth star. Four parallel centers would all be inactive and leave no cells.

Keep any $n$ rows and all $n$ columns. Draw an auxiliary graph on them, adding one edge for each fixed pair with both ends kept. Ignore repetitions. By the [plane crossing argument](Planar.md#3-every-three-rows-and-three-columns-require-a-crossing), any three rows and three columns contain an edge. There are at most as many edges as degree-four vertices.

## Exact minimum for the auxiliary graph

Color $n$ vertices red and $n$ blue. Forbid independent sets with three of each color. The upper bound comes from splitting red into two balanced cliques and adding no other edges. We prove the matching lower bound.

Among graphs with the fewest edges, maximize the sum of squares of the sizes of the classes of same-color vertices with identical closed neighborhoods. Adjacent vertices of the same color have equal degree. Otherwise copy the lower-degree vertex over the higher-degree one, keeping them adjacent. Any new forbidden independent set using the copy would also work with the original. If two adjacent same-color vertices are in different classes, copy one vertex of the larger class over one of the smaller. The edge count stays fixed and no surviving class splits. This increases the sum of squares, a contradiction. Consequently each color is a union of disjoint cliques, with complete or empty adjacency between classes of opposite colors.

If either color has at most two classes we are done. Otherwise divide class sizes by $n$. Let $A,B$ be the total weights of the two largest classes in red and blue respectively, taking $A\ge B$. Let $u$ be the largest red weight and $s=A+B$. Write $x,y$ for half the sum of the squared weights in red and blue respectively and $z$ for the cross-edge count divided by $n^2$. The total edge count is $n^2(x+y+z)-n$.

For each red class record its neighboring blue weight. Let the three smallest records be $r_1\le r_2\le r_3$. Their sum is at least $1-B$, since at most two blue classes can avoid all three red classes. The weighted mean $z$ of all the records satisfies

$$
z\ge r_1+(1-u)(r_2-r_1)+(1-A)(r_3-r_2)
\ge (1-B)\min\{1/3,(1-u)/2,1-A\}.
$$

The second inequality uses $r_1+r_2+r_3=3r_1+2(r_2-r_1)+(r_3-r_2)$.

The classes beyond the first two contribute at least $(2-s)/(2n)$ to $x+y$ since every positive weight is at least $1/n$. It remains to show that the first two classes of each color together with $z$ contribute at least $1/4+(s-1)/(2n)$. They contribute at least $(A^2+B^2)/4+z$. Consider each choice in the minimum.

1. For $1/3$, subtracting $1/4$ leaves at least $(3s^2-4s+2)/24$ by $B\le s/2$. This is positive and exceeds $(s-1)/6$ since $3s^2-8s+6>0$.
2. For $(1-u)/2$, use the exact red contribution $(u^2+(A-u)^2)/2$. Subtracting $1/4$ leaves at least
   $$
   u^2/4+(A-u)^2/2+(1-u-B)^2/4\ge A^2/6.
   $$
   This suffices because $A^2\ge 2A-1\ge s-1$.
3. For $1-A$, subtracting $1/4$ leaves at least
   $$
   (s-1)^2/4+(1-A)(1-B)/2\ge (s-1)^2/4+1/(2n^2),
   $$
   which suffices by completing the square.

Thus $x+y+z\ge1/4+1/(2n)$. Rounding the edge count up gives exactly $\lceil n^2/4-n/2\rceil=\lfloor(n-1)^2/4\rfloor$.

[The checker](cover.py) enumerates admissible quadruples on two boards by reducing label pairs modulo the span of the stars. It also searches all labeled covers through the optimum for $n=3,4,5$ and checks the inequalities on all pairs of class-size partitions through $n=20$. Run `python3 -B cover.py` and compare [the output](cover.log).
