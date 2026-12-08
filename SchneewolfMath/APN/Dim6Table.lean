import SchneewolfMath.APN.Checker

namespace SchneewolfMath.APN

/-- The phase-0 open-butterfly table, in the encoding `x + 8*y`. -/
def dim6Table : List Nat := [
  0, 10, 60, 22, 27, 33, 47, 53, 30, 21, 1, 46, 48, 13, 38, 63,
  49, 25, 42, 36, 20, 9, 3, 56, 45, 17, 26, 4, 50, 61, 8, 37,
  59, 5, 40, 51, 19, 31, 14, 39, 34, 58, 18, 43, 52, 24, 11, 6,
  12, 16, 28, 35, 44, 7, 54, 62, 23, 57, 41, 32, 2, 29, 55, 15]


end SchneewolfMath.APN
