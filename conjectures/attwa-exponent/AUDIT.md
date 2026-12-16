# Scope and verification

## Source and claim

Yamaan Attwa, Anurag Bishnoi, David Fabian and Christoph Spiegel, [Maximum degree of Ramsey co-critical graphs](https://arxiv.org/pdf/2612.23273v1), pp. 2–3 and §6, p. 23, Question 1. The question concerns two copies of one 2-edge-connected graph. Copies need not be induced. The noncomplete host admits an avoiding coloring, but adding **any** missing edge prevents **every** avoiding coloring. The exponent uses infinitely many graphs up to isomorphism, with coefficient one in the degree condition.

The authors' diameter bound gives the reciprocal replacement-distance exponent. They obtain tight exponents for cliques and, with two colors, for the four-cycle. This proof gives a strict gap of at least $1/973$ for a specific eight-branch graph. It uses a bound on high-codegree pairs in an $H$-free graph, then counts possible tips of two arms at a missing long-branch edge. The only existence input for nonvacuity is the classical finite clique Ramsey theorem. No exact value of the new graph's exponent, cycle-family result (Question 2) or general classification is claimed.

## Independent review

A mathematical reviewer working independently of the package author checked the replacement-distance argument edge by edge: the 14 short-branch edges have replacement distance three and the six long-branch edges have replacement distance seven. The review checked the labeled four-cycle step, including the three witnesses outside the selected seven-set, the six collision cases, and the removal of edges with too many heavy labels. For the transfer to co-critical hosts, it checked the deletion split at each long-branch edge, including both zero-length arm cases. The co-criticality hypothesis quantifies over every coloring after an edge is added, so in particular it applies when the new edge is colored red in an arbitrary avoiding coloring of the original host. The resulting red copy must use that edge. Counting its detour or its two arm tips gives the order–degree bound used in the proof.

A separate source and specification review matched the claim to Question 1, checked that copies are ordinary subgraphs, and verified the strict comparison $20/139>1/7$ without interpreting the lower bound as an exact exponent or an answer to Question 2. Both reviews exercised the finite checker; these tests check the specified examples, deletions, collision counts and exact arithmetic, not the inequalities for all hosts or the co-criticality theorem.

## What the finite checks establish

The standard-library checker uses integer and rational arithmetic with explicit checks that remain active under Python optimization.

- It constructs the 14-vertex graph and tests its bipartition, all 20 replacement distances and the six ways the long branch can split. An embedding search accepts the target and $K_{4,10}$, rejects each one-edge deletion and $K_{4,9}$, and distinguishes a labeled four-cycle with three fresh witnesses from one with two witnesses identified.
- It checks the nine-vertex split probability, the exponent comparisons, and the closed-walk and repeated-vertex inequalities for all 1,099 labeled simple graphs of orders one through five.
- A separate placement test enumerates 8,640 different copies as edge sets in a fixed $K_{4,10}$. It removes each edge from the copy itself, not from the ambient complete bipartite graph. With the terminal order fixed in reverse it tests 120,960 short detours and 8,640 instances of each of the six long-arm splits.
- Of 1,000 representative triples drawn from a seven-set and three additional labels, exactly six give injective maps. Another 350 deterministic pivot instances test heavy-label deletion, local multiplicities, the six overlap and equality counts, and the resulting embeddings. These instances have nine vertices on the pivot side, so four labels have at most nine common neighbors. They intentionally need not be $H$-free, to exercise the embedding implication as well as collisions.

The estimates uniform in the order and degree, the coloring argument and the infimum calculation are written mathematics, not conclusions of a finite search. The manuscript and checker were prepared with AI assistance. These checks do not constitute formal verification, a priority determination or human peer review.
