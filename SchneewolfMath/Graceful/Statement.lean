import SchneewolfMath.Graceful.Defs

namespace SchneewolfMath.Graceful

/-- The current headline statement, compiled in hosted CI. Its proof lives in
`Small.lean`, whose nine-vertex certificate modules are checked offline. -/
def CurrentGracefulBound : Prop :=
  ∀ n ≤ 9, ∀ par : ParentArray n, TreeIsGraceful par

end SchneewolfMath.Graceful
