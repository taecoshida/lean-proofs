# The cyclic deck construction with fresh doubling vertices

This completes the two vertex ranges of the cyclic theorem in Hexagon 2612.09051v1. Run `bash verification/long.sh` to rebuild all dependencies and check the declarations.

[FullCyclic](FullCyclic.lean) proves `OB.Rim.Long.common_cyclic` for every k ≥ 2 and n ≥ 6k+2. For one fixed deck on n vertices, rational 2-trees realize all cyclic orders from 1 to 2^k−1 with torsion-free proper cards. In particular this covers 14–21 vertices for two bits and 20–21 vertices for three bits. The [compact construction](../universal/CyclicDeck.lean) already handles k ≥ 4 and n ≥ 5k+2.

Both use the same abstract proof for a cut matrix, the same binary digit faces and the same conditional interchange. This version uses one fresh vertex for each doubling and a final unused doubling vertex. The rim runs from that auxiliary vertex at each digit to c, z and the next d, then to the next auxiliary vertex. Padding goes on the last zero step. [FreshEdges](FreshEdges.lean) checks the absent chords, [FreshTrace](FreshTrace.lean) telescopes this rim, [FreshTest](FreshTest.lean) handles support and [FreshSymmetry](FreshSymmetry.lean) checks the actual triangle counts.

This is the one-factor theorem. It does not itself combine different factors on one vertex set.
