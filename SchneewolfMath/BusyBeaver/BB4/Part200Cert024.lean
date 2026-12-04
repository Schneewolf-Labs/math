import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1964M : Machine 4 := unpackMachine4 21321551217
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd303f40ff1300f4c3fd300c43ff0cffc333f0000c033f003fc000f1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc3ff03fcc3fcecff38c0ff0cf3b300ecc33803f20c3cb30f203fcb33ce
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 2121559217
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3bc3f200f3b03f2f03f403f230fcb00fdcc3c400fdc03c40030300c000f10c3c4c0fd
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ffffcc300fcffcfcff30ffccfff3c3fcff3ce03fcf33cef0f3833ce3cf38cff3
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 14921559217
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03fcc0fcf03f0cf3bf0fd00fc80ff3cc3f4c0fd0c3f7f030000c0f030003c4f0fd
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 841575217
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83fdcff4ccec0f40f10fc43f000c0cf03fc30fd
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 841583217
noncomputable def c1968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38fce0fc83fdcff4cce03f4ff1c0f4cf100c00f10fc70fd
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  decide +kernel
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 8521591217
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf33383f23fc8fcecff733dc3f40f100c0330c0f4cf2
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 21321591217
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33383f23fc8fcecff703dc3f40f100c03f00fc4cf2
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 2127847337
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc0cf00f3833ce03fcc00f10c3c4000c000c0c030c003003f2
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 2127847457
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf3800ce30fcbc3f2c033b00f100fc83031000c3003c003c703f2
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3ffcffff30003fcff30ffcf0ff3fcf380ff333fcf3ff3
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 2127847537
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff000f1c0ff300fc00ff00ffcc00f00ff033fc003f0000c0c0f030fc000fc
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cf03fccc0cf30f3c33ce03f3803f203fc43ff103fc83fce
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 3407855217
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38c3f2f0fc833cec003403f2000c000f1c03c703f2
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfff3fffccc0cff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 3407895217
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc0cf00f3833ce03fcc000dc003400f1000c0c0300c3c403f2
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 3407975217
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f403fdc00f40ff10ffc400fd003c40ff033fc003f0000c0c0f030fc033f1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cf03fccc0cf30f3c33ce03f3803f203ff70ffd03fc83fce
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 8527863217
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c43f1003403100c0c303cc0331
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cfce03c83f233383f3
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 8527871217
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33033cc03300c3833ce003cf303200fc800f1000c0333003334300e
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 8527879217
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03c3f3003c30f33380cd0fc8f3000c0c3003c4fce
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 8527895217
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cfce0fcf30f0fc80f1033433000c0c303cc0cce
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 8527903217
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcccce3f3b00f03c80f10334f3000c0c300cc43f2
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 8527911217
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb333233337303200cc800f1033c43330000c00330cccc00ccd
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc0ff33033cc033303cf330ecc038330e0cf380cf3
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 8527919217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20334cf20fc8f3000c0c300cc00f1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3f383330fcf30f
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 8527943217
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c7cf1ffc7c3100c0c303cc3f31
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cfce03f43f233383f3
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 8527951217
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033cc0f303fcc33ce0cc3b330e300cc03f2333f73032003c400300ccc33330033f7300e
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 8527975217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcccce3f3b00f03f40f10fc4f3000c0c300fc03f2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 8527983217
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cfce0fcf30f0fc83f103f4f3000c0c3003c4cce
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 8527991217
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3c0fd0fc8f3000c0c3003c4cce
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 8527999217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3c0fd0fc8f3000c0c3003c4cce
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 9807847217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3380f20fc8f3100c003130c40f1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f3f383f3003c30f
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 14927847237
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3b03ce30f3bc3f2c0fc8c3f200f3b30f1c03c430f1cc0300030300c0300c003c403f2
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffffcf3ff33ffcc00fff3fcf0ff333fcff3ceccf38f3ce03fcc3ff3
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 14927847277
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ffc0ffcc3cfc0330c3cc0ff33c03b303200fc800f1000c3300c300c833ce
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 14927847297
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0cf38c03303fcf3032000c3300c003c403f2
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 14927847377
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3bc00e0cf3b000ef0fc8000e3003b03f20c0c803f2003c400300c033300cc03c4c3f2
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffffcf3ff33ffcc00fff3fcf0ff333fcf0033fcf38003303fcc3ff3
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 2) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 14927847477
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc3fcf0ff303fc33ce03fcc30fffc0c800f13c0c8f03c000c3303cfc0f003f2
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 14927847497
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc0ff33c0cff033303fff03200fcbf03c000c3303c003c433ce
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 14927847597
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xc0ff0cf380ff3003c40030cc0f003f2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 16207855217
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3b03ce30f3bc3f2c0fc8c3f200f3b300dcc3c4300dc03c40030300c000f10c3c403f2
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ffc03fcc0fffffcf3ff33ffcc00fff3fcf0ff333fcff3ceccf38f3ce03fcc3ff3
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 21327863217
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce0fc8cce0fcc3cd00340cd00c403033c0ff003c40f2
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 21327871217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3383f10f343f20fc0ff000c00f033c00f1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0f38fce0fcf03f
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 21327879217
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f3f383f303fc3f20fc43cd3fc003033c03f003c4cce
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 21327895217
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fcfce0fcf33f0fc80f10f34cf000c03303fc0cce
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 21327903217
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcccce3f3b03f03c80f10f34ff000c0cf00cc43f2
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 21327911217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000fc033f0ccfc03cf0000c030f0cc3c33cf0
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3233f340f320fcc8c3cd003c40ff100f340fcd
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3ccf383fcecff3b3cce03fc83f0ecc33833ce
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f03fcccff3300fcc0ff
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 21327919217
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43cd33c8ff000c0cf00fc00f1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fce0ccf03f
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 21327943217
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd3fc3ff000c0cf0f3c3c31
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc3f3c0ff0ff333bcce3ff7ffd0fc8fce
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 21327951217
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0fc8ff000c0cf003c4cce
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 21327975217
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcccce3f3b03f0ff40f10fc43f000c0cf03fc03f2
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 21327983217
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f33338fcec0fc3f10ff4ff000c0cf003c43f2
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 21327991217
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0fc8ff000c0cf003c4cce
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 21327999217
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0fc8ff000c0cf003c4cce
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 22607847217
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcfce0fcc0ff3338ff10fc8cf100c00f10fc43ce
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 14934247297
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f10c0cb3032cc030030c000c0000c0c0300f0c
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff00fcc0ff3003fcc0330c33833ce000cc00f3
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 854343437
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c313fc3ff000c0cf0f3c033c
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccef338fce3ff7ffd33f7cfd0ff43f2
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 2134247497
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c803f203cf000f13c0cbf03c0ccf3c03c000c0c03c3c0f3333c
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c0ff30c33f30cffc0ccf0f33c33833cecc0cc33f3
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 8534247497
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33380f1f0c83f20cf0f3c00c0c3cf0f3f3c
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cff3ffccccf33cfcf33f3bfcef0cc3f3
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 11094247497
noncomputable def c2017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c003c30f033c
noncomputable def c2017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c3bff2fccbcf20fcbc0e
noncomputable def c2017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2017tll c2017tlr
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fff30fccff3333ccf33ccff3330cfcce3f3bfcef0cfcf3
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tll_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tll.values = true := by
  decide +kernel
theorem c2017tlr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tlr.values = true := by
  decide +kernel
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2017tll c2017tlr (by decide +kernel) c2017tll_closed c2017tlr_closed
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 14934247497
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e33380f1f0c83f20cf0f3c00c0c3cf0f3f3c
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcff3ffcccff33cfcf33f3bfcef0cc3f3
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 21334247497
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f0380f13ff3ffcf0c8f3cfcf3c3c00c0c3c0cf03fc
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3fcfff3f3fccf3f3cffcef338fcef0cc3f3
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 23894247497
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0effcbc0ef3cbc32fcc83f2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffffcc3f33fcccff33cfc33fcccfcef3383ceff3bcf3
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 857535237
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3d03ff43f3dcfcf4ff3dc3cf4cf3d003c700f103cf7cf3d
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 2) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 857535277
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43313cc40f13330fcc00c0cf03fc0c31
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccecf38fcecc380ce03c83f2c03b0ce
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 857535457
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc33f3cfcfff0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fccccefff43f2f33bcfd0ff7f3d0cf4f3d33f4ffd
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 14943943217
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd3fc3ff000c0cf0f3c3c31
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3f30cfcf3f333bcce3ff7ffd0fc8fce
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 2150247237
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 4710247237
noncomputable def c2026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33300c00c30300030c0c
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4cf1f3c7fcc0f333cc3f300f1
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2026tll c2026tlr
noncomputable def c2026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe3fcbff203f8cfe
noncomputable def c2026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tll.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tlr.values = true := by
  decide +kernel
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trl.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026trr.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 5990247237
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3c4c320fcb0f13f33fcc03c4cf1
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffe00cc3feffc8cfef3fb3fe
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3fcfff3003f0cf
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 8550247237
noncomputable def c2028tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26ed7fe4d2f1bb5ff9340000d7eb8924aa0003934546e000e4d1379000050c8de40001432f2500001800000000060292500001805524000143009b8003914
noncomputable def c2028tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc6ed7eb91331bb5fae44cc94d7eb91009bb5fae44546ed7eb912f25006da3ccc9401b68f2f1cb5ff9340272d7fe4d151cb5ff934cc72d7fe4d2f2535fae44
noncomputable def c2028tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512131909940) c2028tlll c2028tllr
noncomputable def c2028tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8de436bd5f13990daf57c4e7836bffa239e0daffe84de436bd5f24ae0daffe84df836bffa331cb5fae445472d7eb912f1cb5fae44003836bffa237e0daffe8
noncomputable def c2028tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc6ed7fdbc409cb5ff6f1026ed7fdbc551bb5ff6f1bc6ed7fdbc400035ff6f1bc94d7fdbc537900036a90000000ca0554900036a98de4000daa732535ff6f1
noncomputable def c2028tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446266660220) c2028tlrl c2028tlrr
noncomputable def c2028tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42066751044) c2028tll c2028tlr
noncomputable def c2028trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92a201b6ef9378bfedbbe8de4ffb5ea93993fed7aa8e64ffb5ea80048065b9e0012ffb6e780000065382bc72d7fdbc731cb5ff6f10000ffb4e093793fed7aa
noncomputable def c2028trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8de2ffb7379398bfedcde0012ffb737a4a8bfedcde4de2ffb737951b806d7cabc6e01b5f2a4aa006d7ca4e62ffb6efa398bfedbbe026e01b5f2b31b806d7ca
noncomputable def c2028trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437595192254) c2028trll c2028trlr
noncomputable def c2028trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc6ff6be32f31bfdaf8cb0001f69d20c09bfdaf8cb546ff6be32d398bfedce68e62ffb7399378bfedce60012ffb739a4a8bfedce68de2ffb73980000ca7483
noncomputable def c2028trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13988dafd5f8e6236bf57e4a88dafd5f4de236bf57e3788dafd5fbc9436be34f3250daf8d35473f6be32ef1cfdaf8cbcc73f6be32c0048dafd5f
noncomputable def c2028trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42141939915) c2028trrl c2028trrr
noncomputable def c2028tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446185127134) c2028trl c2028trr
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1450816042737) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd7fc6d7bfed00da01940018000), (unpackWindows 23 3 5 0x198e6f1caa39027398def1baa37026f255239927328de49bc954947314e631bc5378c951cc9579280048000), c2028t⟩
theorem c2028tlll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlll.values = true := by
  decide +kernel
theorem c2028tllr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tllr.values = true := by
  decide +kernel
theorem c2028tll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512131909940) c2028tlll c2028tllr (by decide +kernel) c2028tlll_closed c2028tllr_closed
theorem c2028tlrl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlrl.values = true := by
  decide +kernel
theorem c2028tlrr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlrr.values = true := by
  decide +kernel
theorem c2028tlr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446266660220) c2028tlrl c2028tlrr (by decide +kernel) c2028tlrl_closed c2028tlrr_closed
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42066751044) c2028tll c2028tlr (by decide +kernel) c2028tll_closed c2028tlr_closed
theorem c2028trll_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trll.values = true := by
  decide +kernel
theorem c2028trlr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trlr.values = true := by
  decide +kernel
theorem c2028trl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437595192254) c2028trll c2028trlr (by decide +kernel) c2028trll_closed c2028trlr_closed
theorem c2028trrl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trrl.values = true := by
  decide +kernel
theorem c2028trrr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trrr.values = true := by
  decide +kernel
theorem c2028trr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42141939915) c2028trrl c2028trrr (by decide +kernel) c2028trrl_closed c2028trrr_closed
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446185127134) c2028trl c2028trr (by decide +kernel) c2028trl_closed c2028trr_closed
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1450816042737) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 12390247237
noncomputable def c2029tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c2029tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3333f0cf03030ccc300cc
noncomputable def c2029tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2029tlll c2029tllr
noncomputable def c2029tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1cf30fccff330f1
noncomputable def c2029tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c8f32ffc4c32f0cbf32
noncomputable def c2029tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2029tlrl c2029tlrr
noncomputable def c2029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2029tll c2029tlr
noncomputable def c2029trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe3fcbff233f83fe
noncomputable def c2029trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff330fcf33330cfc330cccf33
noncomputable def c2029trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2029trll c2029trlr
noncomputable def c2029trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fffcc00fc03fc0f
noncomputable def c2029trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2029trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c2029trrl c2029trrr
noncomputable def c2029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2029trl c2029trr
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tlll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlll.values = true := by
  decide +kernel
theorem c2029tllr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tllr.values = true := by
  decide +kernel
theorem c2029tll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2029tlll c2029tllr (by decide +kernel) c2029tlll_closed c2029tllr_closed
theorem c2029tlrl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlrl.values = true := by
  decide +kernel
theorem c2029tlrr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlrr.values = true := by
  decide +kernel
theorem c2029tlr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2029tlrl c2029tlrr (by decide +kernel) c2029tlrl_closed c2029tlrr_closed
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2029tll c2029tlr (by decide +kernel) c2029tll_closed c2029tlr_closed
theorem c2029trll_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trll.values = true := by
  decide +kernel
theorem c2029trlr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trlr.values = true := by
  decide +kernel
theorem c2029trl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2029trll c2029trlr (by decide +kernel) c2029trll_closed c2029trlr_closed
theorem c2029trrl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trrl.values = true := by
  decide +kernel
theorem c2029trrr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trrr.values = true := by
  decide +kernel
theorem c2029trr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c2029trrl c2029trrr (by decide +kernel) c2029trrl_closed c2029trrr_closed
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2029trl c2029trr (by decide +kernel) c2029trl_closed c2029trr_closed
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 14950247237
noncomputable def c2030tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2030tll c2030tlr
noncomputable def c2030trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2030trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2030trl c2030trr
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tll.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tlr.values = true := by
  decide +kernel
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030trl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030trl.values = true := by
  decide +kernel
theorem c2030trr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030trr.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2030trl c2030trr (by decide +kernel) c2030trl_closed c2030trr_closed
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 17510247237
noncomputable def c2031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2031tll c2031tlr
noncomputable def c2031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2031trl c2031trr
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tll_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tll.values = true := by
  decide +kernel
theorem c2031tlr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tlr.values = true := by
  decide +kernel
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2031tll c2031tlr (by decide +kernel) c2031tll_closed c2031tlr_closed
theorem c2031trl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031trl.values = true := by
  decide +kernel
theorem c2031trr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031trr.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2031trl c2031trr (by decide +kernel) c2031trl_closed c2031trr_closed
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 18790247237
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3c7c320fcb0f13f33fcc03c4cf1
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffef0cc3feffc8cfef3fb3fe
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff3f0ffcff
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 21350247237
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd0dafe6406b8d7e75139ae35f9d4406b801b68f35ca0003934e46e000e4d39ae006da3c026e000e451379000050c8de40001432f250000180000000006029250000180e524000143000035f9d24
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35c88dafcdfe6b836be34c0048dafcdf0000329d20c09b806d7cae46e01b5f281ae0daf8d3d72201b6ef8000006538200120196e7937900036a90000000ca0794900036a98de4000daa75ca006d7ca
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697175887460) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdaf00da01940018000), (unpackWindows 13 3 5 0x735c06b9ae6800d7237026fae5237926f2e525ae440048000), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697175887460) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 23910247237
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 25190247237
noncomputable def c2035tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300033c0c
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2035tll c2035tlr
noncomputable def c2035trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfecfc8ff2ffcbcfe
noncomputable def c2035trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tll.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tlr.values = true := by
  decide +kernel
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trl.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035trr.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 870271257
noncomputable def c2036tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00dfc33000f1c03c4f030000c03030cc0c0f0cc
noncomputable def c2036tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2c00c803f2c0fc830cdc0334c0cdf033730cd
noncomputable def c2036tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2036tll c2036tlr
noncomputable def c2036trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3ccff8f3fefcffb303e000fb003e300f833fe
noncomputable def c2036trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c2036tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c2036trl c2036trr
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2036t⟩
theorem c2036tll_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tll.values = true := by
  decide +kernel
theorem c2036tlr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tlr.values = true := by
  decide +kernel
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2036tll c2036tlr (by decide +kernel) c2036tll_closed c2036tlr_closed
theorem c2036trl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trl.values = true := by
  decide +kernel
theorem c2036trr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036trr.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c2036trl c2036trr (by decide +kernel) c2036trl_closed c2036trr_closed
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 870295257
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc30cd00fc833fe3c33000f1000c0f03000c33c00d
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 870375257
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7c03d03f30ffcc003c4fff03c330f3f0000c0f0f003fc0f3cc
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe03fcc03f203fc833fe03ff7cffd00ff7c3fd0cff43ffd
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 870383257
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f20cff8f0f1000c0f0cc003c7c03d
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 870263277
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f0cc000c700313c033f00c000c33030fc0c0f0cc
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f2c03cbc0f23c337f0cdc0037c00df0337c032
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2040tll c2040tlr
noncomputable def c2040trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc33feccffbf3fe0c3fb30fef0fcbc03efc0fbf0fe
noncomputable def c2040trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcf0ff3f3fccfff33cfcff3f300fcf03f3f0fcc0ff3
noncomputable def c2040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2040trl c2040trr
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040trl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trl.values = true := by
  decide +kernel
theorem c2040trr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trr.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2040trl c2040trr (by decide +kernel) c2040trl_closed c2040trr_closed
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 870295277
noncomputable def c2041tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c33cf03fcc03f30cfcc3ff303ccc03330cccc3f030000c3303000cc3f330
noncomputable def c2041tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc33ff0cfcc33330c3cc333f0cf0c30030c30c30f00ccffc3300cfc030330c
noncomputable def c2041tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c2041tlll c2041tllr
noncomputable def c2041tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4c0cdfff333fcc3ff3000f13cf33fcccccf333ccc3c333f0cc3f333f3cc
noncomputable def c2041tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f34c032f0f37fccd30f34cfcdcf337cccd0f3340ccd3c337f0cd33334fccd
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2041tlrl c2041tlrr
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c2041tll c2041tlr
noncomputable def c2041trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc8c03ef0fc803f230fc8cff2333c80cf2c33c8c0f2003cb00f2f03cbccf2
noncomputable def c2041trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333fbccfe3c3f830fecc3fbf0fe303f8cf3ef3cf8c33e3c0fbf03ef0cfbc0fe
noncomputable def c2041trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2041trll c2041trlr
noncomputable def c2041trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff830f30fff8cffef3ff8fffe3cffbc3fe0cffbfcfecf3f8fcfe30ffbf3fe
noncomputable def c2041trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff30ffcff3f303fcf3ff3ccfcfc3f30cfcc03f33c3cff0f330fccf3f3
noncomputable def c2041trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2041trrl c2041trrr
noncomputable def c2041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2041trl c2041trr
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c2041t⟩
theorem c2041tlll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlll.values = true := by
  decide +kernel
theorem c2041tllr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tllr.values = true := by
  decide +kernel
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c2041tlll c2041tllr (by decide +kernel) c2041tlll_closed c2041tllr_closed
theorem c2041tlrl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlrl.values = true := by
  decide +kernel
theorem c2041tlrr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlrr.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2041tlrl c2041tlrr (by decide +kernel) c2041tlrl_closed c2041tlrr_closed
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041trll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trll.values = true := by
  decide +kernel
theorem c2041trlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trlr.values = true := by
  decide +kernel
theorem c2041trl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2041trll c2041trlr (by decide +kernel) c2041trll_closed c2041trlr_closed
theorem c2041trrl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trrl.values = true := by
  decide +kernel
theorem c2041trrr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trrr.values = true := by
  decide +kernel
theorem c2041trr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2041trrl c2041trrr (by decide +kernel) c2041trrl_closed c2041trrr_closed
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2041trl c2041trr (by decide +kernel) c2041trl_closed c2041trr_closed
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
