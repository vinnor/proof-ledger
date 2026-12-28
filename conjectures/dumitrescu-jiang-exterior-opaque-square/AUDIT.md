# Source, scope and checks

## Prior work and claim

Dumitrescu and Jiang, [*The opaque square*, arXiv:1311.3323v1](https://arxiv.org/pdf/1311.3323v1), define opacity using full lines on p. 1 and permit disconnected barriers. On p. 2 their exterior class includes the boundary and excludes the open square. Section 5, p. 20, Conjecture 2 proposes exterior optimum 3. The three-side example has that length; a shorter exterior example is enough to disprove optimality, without assuming that a minimum is attained. This does not answer their Conjecture 1 or optimize over exterior, connected, single-arc, interior or unrestricted barriers.

The same authors restate this question in [*Computational Geometry Column 58*](https://doi.org/10.1145/2556663.2556679), ACM SIGACT News 44(4), 73–78 (2013), §4, open problem 6, second assertion (p. 77; [author manuscript p. 5](https://www.adriandumitrescu.org/column58.pdf#page=5)). Only that second assertion is answered here; the first concerns whether an unrestricted optimum can be interior.

Kawamura, Moriyama, Otachi and Pach, [*A lower bound on opaque sets*, arXiv:1403.3894v2](https://arxiv.org/pdf/1403.3894v2#page=3), §2, equation (1), give the standard characterization of opacity by containment of all directional projections. Their Figure 1's third barrier uses two sides and half a diagonal inside the square; Figure 2 concerns a disk. Neither is the exterior-square witness here. Barba, Beingessner, Bose and Smid, [*Computing Covers of Plane Forests*](https://www.cccg.ca/proceedings/2013/papers/paper_18.pdf), §1, describe the coverage-preserving merger of intersecting component hulls. Neither principle is claimed as new. Here the endpoint of the detached segment is in the hull of the three-edge path; the proof verifies the merger directly without a general-position hypothesis.

## Independent line-space check

In physical coordinates write the segments as bottom, left, upper-right horizontal and spur, in that order. The program scales both coordinates by ten. For each nonzero normal, the projected interval of a closed segment contains precisely the heights of the parallel full lines that hit it. The target heights are the closed interval between the least and greatest corner projections.

For normals `(1,t)`, the projection of each marked point is affine in real `t`. Distinct affine functions can exchange order only at a computed equality. Between two successive equality slopes (or on either unbounded tail), every comparison between endpoint heights has fixed sign. Thus the ordered endpoint levels, and the segment intervals covering the levels and intervening gaps, have constant combinatorics there. The checker tests the eight equality slopes separately, one representative in each of nine open cells, and the missing projective direction `(0,1)`. For each normal it checks all distinct endpoint heights and one rational midpoint per consecutive gap intersecting the target. The extreme corner values are among the marked levels. There is no untested family of tangencies, offsets or directions.

The exterior check uses a sufficient condition that holds for these segments: each lies in a single closed outer coordinate halfplane because both endpoints do. The integer squared lengths in scaled units are 100, 100, 25 and 20; the strict comparison is with 25, not a rounded square root.

## Breaker controls and limits

Each line below hits the square and exactly the specified segment, so deleting any one segment makes this particular witness fail. Equations use the **unscaled** coordinates.

| Deleted segment | Missed line |
|---|---|
| Bottom | `x − y = 1` |
| Left | `y = 1/2` |
| Upper-right horizontal | `x + y = 2` |
| Spur | `x + y = 5/4` |

Two controls are tangent at corners. For the last control the intersection with the spur is outside the square, as the source definition permits. Four indispensable segments in this construction do not establish a lower bound on the number or total length of segments in a different barrier. The certificate concerns only the stated rational witness; the paper gives the mathematical proof.
