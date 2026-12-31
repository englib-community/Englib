# Engineering practice and education (4010)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Practice.Assembly` | assembly order; what must come off to reach a part | **every part goes in before the parts in its way**; the removal list is exact |
| `Practice.AssuranceCase` | GSN assurance cases (core notation): permitted links, no circular support | **every goal is supported, down every line of the argument, by passing evidence** |
| `Practice.Availability` | share of the time a system works (MTBF, MTTR, copies) | **at least the target**; one more copy never hurts |
| `Practice.Budget` | mass, power or cost over a tree of subsystems | **every total within its allocation; nothing counted twice or missed** |
| `Practice.CalibrationChain` | calibration chains, from a reference standard down | **each step within its limit** |
| `Practice.Contingency` | risk contingency | **the expected cost of risks is at most the cost if all of them happen** |
| `Practice.Decision` | weighted decision matrix | **an option at least as good on every criterion scores at least as high** |
| `Practice.Derating` | parts kept below their rating | **a derated part is also within its rating** |
| `Practice.EndOfLife` | end of life: how much of a product is reused or recycled | **the share that counts meets the target** |
| `Practice.Estimate` | three-point (PERT) estimate | **the PERT mean lies between the optimistic and pessimistic values, and adds over tasks** |
| `Practice.FMEA` | failure modes and effects | **every part has a mode; every serious mode has an action that brings its risk below the level** |
| `Practice.FailureTolerance` | networks that keep a source and a user connected when parts fail | **any `k` failures leave a route** (from `k + 1` disjoint routes); **a cut of `c` elements separates them** |
| `Practice.FaultSpread` | faults that spread, and the barriers that stop them | **a closed set with no hazard: no fault reaches a hazard** |
| `Practice.Grading` | weighted marks | **the weighted mean lies between the lowest and the highest mark** |
| `Practice.Margin` | factor of safety and margin | **margin ≥ 0 exactly when the demand is within the capacity**; partial factors multiply |
| `Practice.McDc` | modified condition/decision coverage of a decision | **every condition independently affects the outcome in two of the tests** |
| `Practice.MixUps` | mistake-proofing: plugs and parts that could be swapped or turned round | **no part fits another's place; none goes in the wrong way round** |
| `Practice.OperatingRange` | parts rated for where they are used | **every value the place reaches is within the rating** |
| `Practice.Pareto` | choosing between designs | **best for weights is never beaten everywhere** |
| `Practice.Requirements` | requirements traced to evidence | **every requirement leads down to passing evidence** |
| `Practice.Risk` | accidents with several causes | **bound of the chance** |
| `Practice.Rounding` | rounding to a step | **rounding to a step `h` moves a value by at most `h / 2`** |
| `Practice.SinglePoints` | single points of failure in a network | **the list is exact: each one cuts, every other part has a way around** |
| `Practice.SpannerSwing` | room to swing an open-end spanner around each bolt | **no obstacle in the slice the spanner sweeps**; each obstacle out of reach or kept apart by a straight line |
| `Practice.Spares` | spare parts for a period (random failures) | **the chance that every stock lasts is at least the target** |
| `Practice.Testability` | faults and the tests that see them | **every fault is seen by some test** |
| `Practice.Tolerance` | stacks of tolerances | statistical stack ≤ worst case |
| `Practice.ToolRoom` | room for a socket or key over each bolt | **no obstacle in the tool's way, enough height**; checked without comparing every pair |
| `Practice.TraceMatrix` | trace matrix of a life cycle | **every item traces down and up, or is a declared exception** |
| `Practice.TradeOff` | trade-offs between options | **no option beats the chosen one on every point** |
| `Practice.UncertaintyBudget` | measurement uncertainty budgets (GUM) | **expanded uncertainty within the limit, exactly** |
| `Practice.WaterSupply` | water for a camp or a village | **the taps planned are enough**; the tank lasts the days computed |
