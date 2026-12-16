import NetCheck.Dev.States3Shard

/-!
# Sharded v3 states check: skeleton parser and shard boxes (hand-written)

Whole sharded certificates come with the generated vectors (`gen/net/vectors.py states3`): a
shard's certificate depends on its parameter box (tracked roots and hulls), so it is produced on
that box.
-/

namespace NetCheckTests.States3Shard

open NetCheck

example : (parseSSkel3 "NSS Z").isSome = true := by native_decide
example : (parseSSkel3 "NSS S 6 300 Z S 0 5 Z Z").isSome = true := by native_decide
example : (parseSSkel3 "NSS S 6 300 Z").isSome = false := by native_decide
example : (parseSSkel3 "NSS Z Z").isSome = false := by native_decide
example : (parseSSkel3 "NS3 Z").isSome = false := by native_decide
example : (parseSSkel3 "NSS P").isSome = false := by native_decide

/-- The shard boxes in prefix order; a cut outside the box fails. -/
def b2 : Box := [(0, 10), (0, 4)]
example : skelBoxes 4 (.split 0 5 .shard (.split 1 2 .shard .shard)) b2 =
    some [[(0, 5), (0, 4)], [(5, 10), (0, 2)], [(5, 10), (2, 4)]] := by native_decide
example : skelBoxes 4 (.split 0 11 .shard .shard) b2 = none := by native_decide
example : skelBoxes 0 (.split 0 5 .shard .shard) b2 = none := by native_decide

end NetCheckTests.States3Shard
