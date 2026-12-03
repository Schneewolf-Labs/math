import SchneewolfMath.BusyBeaver.Simulation

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace SchneewolfMath.BusyBeaver

-- Keep elaboration from expanding the semantic proposition while unifying times.
attribute [local irreducible] HaltsFrom

/-- bbchallenge string: `1RB1LB_1LA1RZ`. -/
def champion2 : Machine 2 := fun q s =>
  if q.val = 0 then (true, if s then .L else .R, some 1)
  else (true, if s then .R else .L, if s then none else some 0)

/-- bbchallenge string: `1RB1RZ_1LB0RC_1LC1LA`. -/
def champion3 : Machine 3 := fun q s =>
  if q.val = 0 then (true, .R, if s then none else some 1)
  else if q.val = 1 then (if s then false else true, if s then .R else .L,
    if s then some 2 else some 1)
  else (true, .L, if s then some 0 else some 2)

/-- bbchallenge string: `1RB1LB_1LA0LC_1RZ1LD_1RD0RA`. -/
def champion4 : Machine 4 := fun q s =>
  if q.val = 0 then (true, if s then .L else .R, some 1)
  else if q.val = 1 then (!s, .L, if s then some 2 else some 0)
  else if q.val = 2 then (true, if s then .L else .R, if s then some 3 else none)
  else (!s, .R, if s then some 0 else some 3)

theorem champion2_halts : HaltsIn champion2 6 :=
  haltsAt_sound champion2 6 (by decide +kernel)

theorem champion3_halts : HaltsIn champion3 21 :=
  haltsAt_sound champion3 21 (by decide +kernel)

theorem champion4_halts : HaltsIn champion4 107 :=
  haltsAt_sound champion4 107 (by decide +kernel)

end SchneewolfMath.BusyBeaver
