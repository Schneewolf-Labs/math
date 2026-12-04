import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def c0M : Machine 4 := unpackMachine4 730289217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33300383cd000830e0304cf03fc033000c0c303cc00cd
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2010297217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 3290297217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 4570297217
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 5850297217
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 8410297217
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 9690297217
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030800e0c040c100c0c3000040cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 10970297217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 12250297217
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c2003803303040cd00c0c300c04002
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 14810297217
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 16090297217
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc00e00cc0c2c334002c00b0c2
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 17370297217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033730100c0c300c04f01
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c2c008c02030800e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 22490297217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 23770297217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 730305257
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3030300c1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303ccf02c008302cc0800e
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 730305277
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc03303ccf020c0b302003800203370cd030403030c0c0cc307002
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 730305297
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3030330c1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00e0c0b3023c08033
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 730305457
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc337c0100c0c3030f00c1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cff020c0b3023c0800e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 730305477
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c0c3030f30c1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c0800e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 730305497
noncomputable def c19tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229beab8ab004afaae2ac012b8078ab08a6f8ae2ac012be2b8ab08a620001230128800048c00000000602293800018003ae000060229b8078ab0
noncomputable def c19tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a638669350128e2b84d48a63aae1350128eab84d48a6201e135012880784d404af866aac229be99aab004afa66aac2298e2b84d4
noncomputable def c19tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2378306267824) c19tlll c19tllr
noncomputable def c19tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c535c571753148f15c5d94523c571740090f15c5d4c52000f0765148003c1d8a63a669350128e99a4d40000000c8040070003c5d
noncomputable def c19tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4a38ae189a298807862604a201e189a298e2b86260024cd57174002000050e00255c57175314b355c5d9452cd57174000000a712
noncomputable def c19tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548214881373) c19tlrl c19tlrr
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79693456596) c19tll c19tlr
noncomputable def c19trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c535c335193148f0cd4694523c335180090f0cd468a63a669898128e99a62604a3aae189a298e19a62604a38669898000007893a
noncomputable def c19trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94520000e0c000619a94a0001a66a52931480003830024cd3351800062b894a00255c33519314b34cd469452cd335180006ab894a
noncomputable def c19trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548214844742) c19trll c19trlr
noncomputable def c19trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c52cd5638d314d7158e394535c5638c00957158e34c523c5638e5148f158e34c52000e38e51480038e30024000e38c0090f158e3
noncomputable def c19trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24cd32fac009570cbeb4c52cd32fae514b34cbeb00243c32fad314d70cbeb0024cd5638d3148f0cbeb94523c32fae514d70cbeb
noncomputable def c19trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548177393891) c19trrl c19trrr
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879051179) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377510520358) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x699ac335aae315c007866ab5c5478ab34cae183c300018000), (unpackWindows 7 3 5 0x48128c531001d28a53148000), c19t⟩
theorem c19tlll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlll.values = true := by
  decide +kernel
theorem c19tllr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tllr.values = true := by
  decide +kernel
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2378306267824) c19tlll c19tllr (by decide +kernel) c19tlll_closed c19tllr_closed
theorem c19tlrl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlrl.values = true := by
  decide +kernel
theorem c19tlrr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlrr.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548214881373) c19tlrl c19tlrr (by decide +kernel) c19tlrl_closed c19tlrr_closed
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79693456596) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trll.values = true := by
  decide +kernel
theorem c19trlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trlr.values = true := by
  decide +kernel
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548214844742) c19trll c19trlr (by decide +kernel) c19trll_closed c19trlr_closed
theorem c19trrl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trrl.values = true := by
  decide +kernel
theorem c19trrr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trrr.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548177393891) c19trrl c19trrr (by decide +kernel) c19trrl_closed c19trrr_closed
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879051179) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377510520358) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 730369257
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330ff030303f000c0c3033c33f0
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4fc1c0f43c1c0040c1c3073c1
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3023c0b0020ff73fd0008302
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcc033c3383cecf380f3
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 730369277
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30c0c33333f000c0c300fc0ff0
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff4fc1c3043c1cf040fd
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33800ec03b302c008c020c08f02
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf0330f3b3ce00cc0f3
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 730369457
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fc1ff07c3dc3043c1fff3c0103073c1
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08002c008302cff4ffd33f7cfd0ff7ffd
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30f3b3ce00380cec338033
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 730369477
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f300f3800330c0380f0200038f00e003f400c103f0403f0000c030300c3f00002
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 730377257
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f43c1cf04fc1c0040c100c0c3030330c1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0ce00cc0f33c0800ec008302cc080ce
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 730377277
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f73c13f040fd03070c100c0c3030303c1
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0ce00cc0f33c0800ec008302cc080ce
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 730377297
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd000b3c13f040fd03070c100c0c3030303c1
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f300380ce0c0b3023c0b0ce
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 730377457
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcf04fc1ff040c1c304c3c00c0c30f0043c1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc0cec3380333c0bf02c008302cc0800e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 730377477
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f40023f07fc103f70c10f04c3c00c0c3003073c1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c338033c0cff02003b302f0083023c080ce
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 3290385217
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc03d03f400100c0c300304002
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 4570385217
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e00cc0fd00c0c300304002
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 5850385217
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e00cc00f03f400200c0c3003043c2
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 8410385217
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff00304f3000c0c300cc0cf0
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033c30e00083c20038033
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 9690385217
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc0c103f400100c0c300c04002
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 17370385217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e303803303f400200c0c3003043c2
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 18650385217
noncomputable def c35tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1c7e299b8881f8a66e21c7d299b8881f4a66e2297d299b8871f0cf6d2207c33db480000000c00b1c0003003110000c0297c33db48
noncomputable def c35tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9693dbadf403000d94501c3dbadf4080f6eb7d000003100572c00cf1d71f6eb6e2207dbadb88a5f6eb6e2252c00cf1d
noncomputable def c35tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178210315144) c35tlll c35tllr
noncomputable def c35tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x209433d22ea650cf48b8000020c12a570cf48b949433d22e020adbadf65a6b6eb7d02099badf65a666eb7d01cadbadf401000080e
noncomputable def c35tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x9693d29a58001bae0820143d29a58080f4a6960006eb81c800129a0820004a67148002299c529693d2997800229a082
noncomputable def c35tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 3560498) c35tlrl c35tlrr
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1919347581) c35tll c35tlr
noncomputable def c35trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x209629a2a6a658a68a9a09529a2a6a654a68a9949629a2a6020ae29a5a5a6b8a6960209a29a5a5a668a696014ae29a5949529a2a6
noncomputable def c35trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x8250cfa5bc0300011239690035cfc05000e56794b0001c0e95c000b0f8256eb8a9a995bae2a65cb0001c0d494000b0f
noncomputable def c35trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 88411398822) c35trll c35trlr
noncomputable def c35trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x1c9a27e6c070f49f9b0203d27e6e5a4f49f9ba658a6a5be095bae96f8254a6a5be99529a96f8258a6a5be995bae96f
noncomputable def c35trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x969adb96bc08266e5af96999b96bc082b6e5af969ae27e6c080f6e5af9699a27e6c072b89f9b020ae27e6e5a4f6e5af
noncomputable def c35trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2187894683) c35trrl c35trrr
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178580089199) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1382590102) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x6eb8a64a6ae29a2adb99b3db3d20cf003000), (unpackWindows 12 2 6 0x969a6582552502001ca5701400c94b5cb000), c35t⟩
theorem c35tlll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlll.values = true := by
  decide +kernel
theorem c35tllr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tllr.values = true := by
  decide +kernel
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178210315144) c35tlll c35tllr (by decide +kernel) c35tlll_closed c35tllr_closed
theorem c35tlrl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlrl.values = true := by
  decide +kernel
theorem c35tlrr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlrr.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 3560498) c35tlrl c35tlrr (by decide +kernel) c35tlrl_closed c35tlrr_closed
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1919347581) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trll.values = true := by
  decide +kernel
theorem c35trlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trlr.values = true := by
  decide +kernel
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 88411398822) c35trll c35trlr (by decide +kernel) c35trll_closed c35trlr_closed
theorem c35trrl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trrl.values = true := by
  decide +kernel
theorem c35trrr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trrr.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2187894683) c35trrl c35trrr (by decide +kernel) c35trrl_closed c35trrr_closed
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178580089199) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1382590102) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 730393237
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ccc00c0c30c033ccc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033000b00200383f3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 730393257
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf3000b002003bcf3
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 730393277
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002f3300c100c0c3033330c1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033f00800ec03b033
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 730393477
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc00e303bc0e03040fd00c0c3033f0002
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15258289217
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff00304f3000c0c300cc0cf0
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33300fc30e00080c20038033
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 15258297217
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2003803303040cd00c0c300c04002
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 15258313217
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33300fc30e030800e00cc3cd03040cd33c003030c0f303fc0002
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 731193257
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f400fdf000400c1300f7f00c0c3333030000c030303c033f0cc
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfccf0f3fc3cc03f3000cfc0330000b00020003830f3
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 731193477
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcc00e303bc0e03040fd00c0c3033f0002
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 91417297
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f2003b032c33403203cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 155417297
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0400100c0c303030301
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0f2003b03203370cd00c80f2
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 219417297
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f2003b032c33403203cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 283417297
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303033301
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c00e000c0f2c334032c0cb0f2
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 411417297
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c800e0c040c100c0c3030300cd
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 475417297
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0f2003b03203370cd00c80f2
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 731417297
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0f2003b032c33403203cb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 795417297
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0f2003b03203370cd00c80f2
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 923417297
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c303033301
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33003b03330cc0f2c334032c0cb0f2
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1179417297
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec0cccf200c80f2f3c83010304c0c00c0c30f0300cd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 155417497
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc0700100c0c3030f0301
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f2003b03203370cd00c80f2
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 219417497
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c3030f3301
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f2003b03203370cd00c80f2
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 283417497
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c3030f3301
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030038003c00c0f2c334032c0cb0f2
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 411417497
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03203c800e0c040c100c0c3030f00cd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 475417497
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xef00c03230340cd03c83010304c3c00c0c30000400d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 539417497
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00c03203c800e0c040c100c0c3030f00cd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 731417497
noncomputable def c61tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa6fc6726c2e9bf19c9b0aa6e01f26c2e9b807c9b003abc6726c2e9b800048c002200036a2e93800018000000000602a938000180aa6e00012300ea807c9b0
noncomputable def c61tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9bf27c4ccba6fc9f1332a9bf19c4ccba6fc6713300eaf27c4ccaa6e01f1332e9b807c4ccaa6fc9f26c2e9bf27c9b003aa01f13300eaf19c4cc
noncomputable def c61tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63068162480) c61tlll c61tllr
noncomputable def c61tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12bc6718940eaf19c62503aa01f1896a9b807c625ba6e01f1895d548003e1d4dd2000f87400071987110000000c80400003782012552000f87404a807c625
noncomputable def c61tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x70f8cc550008ce3315400072787390000006f1140020f8cc55aa6fc9f1896e9bf27c625ba6fc67189404af27c62503abc9f18940007198739
noncomputable def c61tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2928078865957) c61tlrl c61tlrr
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19998442732) c61tll c61tlr
noncomputable def c61trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dd2ce33974954cf8ce5d4dd23e33974954b38ce5d7552ce339740074f93c5525523e339740070f93c5500093e331540074f8cc55001cce4f155d548f8ce5d
noncomputable def c61trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1374cf93e5d00080001439374b393e5d25533e4f975d54cf93e5d4dd23e4f974954b393e5d4dd33e339749548f93e5d75523e4f975d54b393e5d
noncomputable def c61trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015631035997) c61trll c61trlr
noncomputable def c61trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d548003bf34dd2000efcc002001bae225520000e0d3748000383001c3e4eb880073393ae2001c3e32b88007338cae2001d3e32b880074f93ae2
noncomputable def c61trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d54cf93bf34dd33e4efcd3748f93bf37552ce4efcd374b393bf375533e32fcd374cf8cbf34dd23e32fcdd54b38cbf34dd2ce32fcdd548f93bf3
noncomputable def c61trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563926515) c61trrl c61trrr
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43154) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1933102165) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe4f9c67003e001b9f26ce4c7c9cf8c67183e300018000), (unpackWindows 10 3 5 0x2e9bd53703aa025400726e975524aa40020000), c61t⟩
theorem c61tlll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlll.values = true := by
  decide +kernel
theorem c61tllr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tllr.values = true := by
  decide +kernel
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63068162480) c61tlll c61tllr (by decide +kernel) c61tlll_closed c61tllr_closed
theorem c61tlrl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlrl.values = true := by
  decide +kernel
theorem c61tlrr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlrr.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2928078865957) c61tlrl c61tlrr (by decide +kernel) c61tlrl_closed c61tlrr_closed
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19998442732) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trll.values = true := by
  decide +kernel
theorem c61trlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trlr.values = true := by
  decide +kernel
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015631035997) c61trll c61trlr (by decide +kernel) c61trll_closed c61trlr_closed
theorem c61trrl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trrl.values = true := by
  decide +kernel
theorem c61trrr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trrr.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563926515) c61trrl c61trrr (by decide +kernel) c61trrl_closed c61trrr_closed
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43154) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1933102165) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 795417497
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c3030f0301
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0f2003b03203370cd00c80f2
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 859417497
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e6f5d7975179bbb5e5d4042f5d7975179b8f5e5d45e6f5d7aae010b8f5e5d4042eed7975179bbb5eab85e6e3d7aae010bbb5eab800260003ac000000001805a4e000060179b800058c042e3d7aae010bd75eab8
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10bd75e72d5e6eed79cb404bd75e72d012eed79cb410b8f5e72d5e6e3d79cb410bbb5e72dcdd601ebc94975807af2585d601ebc9400079da8110000000c80400003ba201bad2000f47404b8f5e72d
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20266878452) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb4800038285d7eaebd97375fabaf65cdd7e76bd94975f9daf6585d7e76bd94975fabaf650021af575740086bced5dbaf3af3b574000001dd4d0001e76a1040007aba8410009af3b576ebcebd5d5d
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3375fabacfbcdd7e76b3ee175fabacfbcdd601eb3ef375800048385d601eb3ee175f9dacfb00080076fa80086bd5beabaf3af56fa80086bcebea0000003264aebc8003beabaf3af3afa89758000483
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872462) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1622381291309) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15d79daf0f5e003beaebced007ad7abaf380018000), (unpackWindows 11 3 5 0x175e579b8217012e0043375c2eb25d775a40020000), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20266878452) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872462) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1622381291309) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 923417497
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03203c800e0c040c100c0c3030f00cd
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1179417497
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32030c800cd00c0400c103334303c0ccf03330000c030300fcc03f3c
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccfff33c0ccf0f33f3cc30ce0cf38030e033c8000e03c383fce
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 155433217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30300c800e030403030c00cd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 219433257
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f0f2c0c80f2003b0cdc3040cdc00403030c0c0c0304032
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 219433277
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c3cb03203c800ec3370c10334c0c00c0c300304032
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 219433297
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c00e03cb0f2c00c03203370cd030403030c0c0cc307032
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 219433457
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c3030f00c1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0c00ec0c80f2c3c8303
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 219433497
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c3030f30c1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0303cb0f20038303
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 1563433217
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0038303030c0cd00c0c300304032
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 2843433217
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 4123433217
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0038303030c0cd00c0c300304032
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 9243433217
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e0c0c0c303040cd00c0c300004032
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 14363433217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038303030c0cd00c0c300304032
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 15643433217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f30300383033c0c03203370cd030403030c0c01c307032
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 475433217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc383030cc83cd00c800e0304ff00004f3000c0c3033c00cd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2075433217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f040cd3307ff003043c10fc0cf0f3c3c3000c0c3003c0ff0
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f0f380cec33b3ce00383323cc80320f34fcd30cb00e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3355433217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c00e00c8c32c038cc10337c3000c0c300304ccd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 5915433217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c8ccd03370cdf337cc1c304cc1300403030c3c300304c0d
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc03f0f3003c30ffccf3333ccc033003b00e0ccc0f3
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 8475433217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c13304f3000c0c30f0c3f30
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f30e0ccf00e00c8c32003830e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 9755433217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f040cd0307ff00004cc1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30fc33830ecc3b3ce00383323cc80320f34fcd30cb00e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 11035433217
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c13304f3000c0c30f0c3f30
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f30e0ccf00e00c8c32003830e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 14875433217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc10337ff00304cc133c3cf000c0c30f0c0ff0
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff00ec33b3ce30c8f320f34fcd00c800e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 16155433217
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc00e00c8c32c038cc10337c3000c0c300304ccd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 18715433217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c8ccd03370cdf337cc1c304cc1f00403030c3c300307c0d
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ffcf330fc33ffccf3333ccfc33003b00e0ccccf3
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 21275433217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334fc10334cc1ffc00c10f07cf003c0cf03cc003030c3c30fcc0ff0
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcf38333c33b30e03383cec038f320038c323f340320cc830e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 22555433217
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c13304f3000c0c30f0c3f30
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30e0ccf00e00c8c32003830e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 25115433217
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cc13034f0d3cc3f3000c0c30f0c00c1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33303cc03fc03830e00c8c32003b30e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 859433257
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c30f0300c1
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc00ec0c8cf2f3c8333
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 859433277
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccc00e33cbcf20ccc03203370cd030403030c3c0cc307032
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 859433337
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0ccc0cd00c8cf23033c0c00c0c3000300c1
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 859433377
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccf20038c0e03040cd00c0c30f030032
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 859433457
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c30f0f00c1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc00ec0c8cf2f3c8333
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 859433537
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c0c3033c3c3c
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0cccff200380ce00c83320f040cd0f34cf2
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 859433577
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0ccc00e00c8cf20c3bf3c0304f3000c0c30f0f00cd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 3483433217
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c30c0070c1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf330038333cccff33
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 4763433217
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf032c334032c30403030c00c1033400e
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 9883433217
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc0f003833333ccc0d033400100c0c300304032
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 16283433217
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c30f0070c1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf330038333cccff33
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 23963433217
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc3330c38cce33cc0cd00c8f3000c0c30030400e
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1179433257
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c03030cc0c33f30
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333400cd30334ccc10fc3000c130304c3c1
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000e30cc80cf200038cc3230f340032300c80332
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc333303ccf0ccec3c3b00ce033380333
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1179433497
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203040cd00c8c3c00c0c303cc0f3c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc330c38cce3f38333
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1179449497
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc03203040fd30f003030c0f303cf000e
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 24475473217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00383c330fc0fd00c0c300304032
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 25115473217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ffd00c80fd00c0c300304cfd
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1307505297
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2003b3f2c0c83f23fcb0fdc3040fdf33003030c0ccc0304032
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 2587505297
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330001
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f200cb0320fc8ff2
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 3867505297
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2003b3f2c0c83f23fcb0fdc3040fdf33003030c0ccc0304032
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 7707505297
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f200380c100c0c3033300fd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 8987505297
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c1c307ccc00c0c303330c01
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2003b3f200cb0320fc8ff2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 10267505297
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3330fcc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c00e0f3b00f0cc8f323ff403230c83f2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 14107505297
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff2003b3f2c0c83f23fcb0fdc3040fdf33003030c0ccc0304032
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 15387505297
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307ccc00c0c303330c01
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2003b3f200cb0320fc8ff2
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 16667505297
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db2ccb3a0003cb35cd8000f5cd73600768072ce8000e00661500038eb9854000000006020b38000180001e0003280003e6b9854
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd4e080038eb9ab500000066af4f05800038200019ae6a740038e59ab501da01d73a000000032013c16000ea74003e659ab5
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31901035752) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3969b080784b32d2e01e15ccb4b80780075d2e00012cd6c780005735b1e00019ad8e08002000040e00000021e480780072d2e
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e15cd579c07800005e701e001d579c0784b355e73c179966558f058eb9956000e3ae9b08f0580039563c163966558f05e6b9956
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046849218) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91444098) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66b91d73996472c8019ae6b2cd403ad732966401c80018000), (unpackWindows 4 3 5 0x1e0782c0038000), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31901035752) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046849218) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91444098) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 20507505297
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd00c800e0304ccc3f30cf000c0c303fc00fd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 21787505297
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3304fcc0304fc1ffc3cf03fc3c3000c0c3033c0ccc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffcf3b0ce0f3b03f0038f320fc8c323ff40320ccb00e
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1307505497
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f4ffc1003f400c10c3f03cfc3c307cff0f0fc3f3f0fc0c00030f00c030300fcc3fff0
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0f0ff38f00f0cf380f0ef0f3bcfce00038ff3200fc8f0323fff40032030cbc00e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 2587505497
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307cfc00c0c3033f3001
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2003b3f200cb0320fc8ff2
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 3867505497
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2003b3f2c0c83f23fcb0fdc3040fdf3f003030c0cfc0304032
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 8987505497
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f4ffc0304c3d33c0ff000c0c303cc0cfc
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf003830e00c83320fc80ce
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 10267505497
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f20038c0e03040fd00c0c3033f0032
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 14107505497
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f430fc0f3f000c10fcc3f3f0000c03030fc0c3fff0
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc33ce0ff38f03f00fc8000e3fff40032030c80f0e
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 15387505497
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307cfc00c0c3033f3c01
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff2003b3f200cb0320fc8ff2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 16667505497
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c5639de794f15de779e50001a65e67400000032013c56000e67400000179bd8af201cefa0003e9978cc000f3d32f400078000ba0000000006022b38000180000e005e3322bccef3be8
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e2000177c078cf4c5df000e39e9918f158e7acb23c5779eb2c8003de7a64601e201cf4b8000000879200013d32878000699438200000bcce0800032f338200080001038078cef3d2e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036563514242) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179e873d5e771cefa65c00bcef300e73d300018000), (unpackWindows 4 3 5 0x1e278ac0038000), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036563514242) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 20507505497
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00c83f200380c100c0c3033f00fd
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 21787505497
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00c103f4ff000c0c3033c0cfc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f3bc3ff3fc3f23ff40320cc800e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 23067505497
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc30e0fc800e33380c103f4f3000c0c3033f0032
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 91513257
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f40320038001030400c00c0c30033003d
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 91513277
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03200380c100c0c3003300fd
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 91513477
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c800e30380c100c0c3003f00fd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 2843513217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380c30f0c03d03f400100c0c300304032
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 4123513217
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e0f0c0fd00c0c300304032
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 15643513217
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e0f0cc3d00c0c3003040fd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 16923513217
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0038c0e0f0c0fd00c0c300304032
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 475513257
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f433dccf70c1cc04f0103073c1
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2c0c83320ff73fd00cb332
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30c380ce0f3b0c3
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part115

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def c138M : Machine 4 := unpackMachine4 475513477
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03803c300fc8000e0c03800c1003f430fc000c0303003c040032
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 731513237
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc00e00cb0320fcc0fd03070c1333003030c300cf3330fd
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 731513257
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300cb032003bcf3
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 731513477
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e303bc0e03040fd00c0c3033f0032
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 5915513217
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd33f7cfd03070c100c0c3030040fd
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 12315513217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cc13f040fdf3c3ff000c0c30f0c00c1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3ce0ccc3f3003b00e00c8c323ccb0ce
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 18715513217
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c800e33f7cfd00cb0c103f7c0100c0c3003070fd
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 3483513217
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f403203070c100c0c30c00703d
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 4763513217
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd00c8cfd03040fd0ff7cf03fc3c3000c0c3033c3ff0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcfcf383f3333c0cec33800e0cc8f32c0383ce
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16283513217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00c800e0fcfc3d00c0c3003040fd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 17563513217
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0ef0383f303f403200c0c30030400e
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1179513237
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f40032c0307f3cc0030400fdccf33c0cc0cf33000c000c0303030330f3cc
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f3f0fcc03f3fffc8000ec0fcc3ff2cffc8cff203fcb0ff2f3fc8fff2
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1179513257
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c0f40fd3fc0ccc00c0c3033c0fcc
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f38cf30fcc3f2cff40320cc800e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1179513477
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203040fd00c8cfc00c0c303cc0ffc
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e303bc0e0c3bf0e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 2971841577
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303fcf2c3c8cf2003b032c304032c00403000f303c03040f2
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 15771841577
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330ffcf2c3c8cf2003b032c304032f00403000f303c03040f2
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1755985217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c83323cf4c3d0cf40323f040c1330733000c3030c3c003d
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f330cf03fc0fcc3300c0cec33830e003b00ecc3bc03
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 14555985217
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c803d0cf4cfdf3c3ff000c3c30fcc00c1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0f38c0303c800e0c38f03
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 23771873217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc800e3f3403233cbff00307f3000c3c30f3c0ccd
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfffffffcff0fff3ff03ff0fcc333338fce3ccf33f
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 731889257
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300c30ccd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 731889357
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd3034f0d3f3400e
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 731889397
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330c3803330cc0320334ccd3f3400e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 731889457
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304f3c00c3c300cf3f3c
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cfc32f33403230c800e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 731889497
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3003bccd00c8c330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 731897237
noncomputable def c162tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c162tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c162tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c162tlll c162tllr
noncomputable def c162tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc333ccc0f33fcc
noncomputable def c162tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f07cc103070c133043c1
noncomputable def c162tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c162tlrl c162tlrr
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c162tll c162tlr
noncomputable def c162trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc3430dc034c0df03730d
noncomputable def c162trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0323f37fcd00c8c32
noncomputable def c162trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c162trll c162trlr
noncomputable def c162trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33830efcc800ec03b30e
noncomputable def c162trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c162trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c162trrl c162trrr
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tlll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlll.values = true := by
  decide +kernel
theorem c162tllr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tllr.values = true := by
  decide +kernel
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c162tlll c162tllr (by decide +kernel) c162tlll_closed c162tllr_closed
theorem c162tlrl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlrl.values = true := by
  decide +kernel
theorem c162tlrr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlrr.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c162tlrl c162tlrr (by decide +kernel) c162tlrl_closed c162tlrr_closed
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trll.values = true := by
  decide +kernel
theorem c162trlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trlr.values = true := by
  decide +kernel
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c162trll c162trlr (by decide +kernel) c162trll_closed c162trlr_closed
theorem c162trrl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trrl.values = true := by
  decide +kernel
theorem c162trrr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trrr.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c162trrl c162trrr (by decide +kernel) c162trrl_closed c162trrr_closed
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 731897257
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c1c3007cc0100307c001000c0f0303c0300c01
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c0cc8000e0c0cf0032c0c3430cd000c80332
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 731897277
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00304030df0c340c01000c0f0303c030fc01
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cfc332000cbc03200cc8000e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 731897337
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd030430d3f3400e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 731897357
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd0c34f0d3f3400e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 731897377
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30430df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccf0e30ccf330038c0e3f340320cc830e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 731897437
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc00e0c38f3300c8fcdff34ccd3c37f0df334332
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 731897457
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c37fc0100304030dfc0040c01000c0f0303c0f0fc01
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300ccbc332cc3340032f00c8000e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 731897477
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x217cbbda5d485f23f6975177cbbda5d485f35f6aae217cbbdaab85df35f6aae177c8fda5d485f23f6aae177c800058c5df23f6aae013e800018000000000601674800018025f2000163177cbbdaab8
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x217cd7da72d25f35f69cb577cd7da72d5df2ef69cb617c8fda72d25f2ef69cb617cbbda72d25f23f69cb6f95807ed1dcace000fc940000fda20185f35f6975000000032010000ef6a04577c8fda72d
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1614060299732) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000060e0026000fdd6f958000382caefed57d972bbfb4ef65042fed3bd9410bfb55f650021aafb57400869ded5dbe57aafb57400269ded5d00015f6a104000007ed4dbe57a77b57404bfb4ef65
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcaefed573ec10bfb55cfbcaefed3b3ec04b8003cfbcaee000f3ec10bfb4ecfbcace000120ef95eabebea0021aafafaaf95e9debea000801fafaaf95807ebea0021a77afa80098000eb3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51602) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62761025) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x355f69de00fd5f69ded0fdaf6abed380018000), (unpackWindows 12 3 5 0x85f2bbe497c8217caee025c0098010be57959c0020000), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1614060299732) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51602) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62761025) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 731897497
noncomputable def c171tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e9bf27c9b0756fc9f26c1d5b807c9b0ba6fc6726c1d5bf19c9b0ba6e000123095b800048c00000000602e93800018004760000602e9b807c9b0
noncomputable def c171tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd2000f8740000f982010000ce61c453748003e1dba6fc9f1331d5bf27c4cc756e01f1332e9bf19c4cc756fc6713300000003201
noncomputable def c171tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202838152396) c171tlll c171tllr
noncomputable def c171tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13e61ce495bf27c625756fc9f18940003398739256fc671895d5bf19c625256e01f1895d5b807c625ba6fc671896e9bf27c625
noncomputable def c171tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12ace339740ea8f8ce5d4dd2ce33976b74b38ce5d4dd23e33976b748f8ce5d0009c673154007719cc55001dc9f315404a8f8ce5d
noncomputable def c171tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 511045) c171tlrl c171tlrr
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202838152741) c171tll c171tlr
noncomputable def c171trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3aace4f9740ea8f93e5d4dd2ce4f976b74b393e5d03ab3e339753748f93e5d4dd33e33976b74cf8ce5d012b3e33976b748f93e5d
noncomputable def c171trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd20000e0c007719cae2001dc9f2b89374800038300080001438000000a892add33e4f9740eacf93e5d0022000f9b4002007cae2
noncomputable def c171trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337026231901) c171trll c171trlr
noncomputable def c171trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4dd33e32fcd374b38cbf3add2ce32fcc0eab38cbf34dd23e32fceb748f8cbf34dd2000efceb748003bf3012a000efcc0ea8f8cbf3
noncomputable def c171trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ab3e4efcc0eab393bf34dd33e4efceb74cf93bf303aa3e4efcd374b393bf303ab3e32fcd3748f93bf3add23e4efceb74b393bf3
noncomputable def c171trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986293644275) c171trrl c171trrr
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281704875) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63002168925) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c9f38ce007c9f26ce4c7c9cf8c67183e300018000), (unpackWindows 11 3 5 0xeadc95bdd3703aa0254008800eadd29ba40020000), c171t⟩
theorem c171tlll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlll.values = true := by
  decide +kernel
theorem c171tllr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tllr.values = true := by
  decide +kernel
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202838152396) c171tlll c171tllr (by decide +kernel) c171tlll_closed c171tllr_closed
theorem c171tlrl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlrl.values = true := by
  decide +kernel
theorem c171tlrr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlrr.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 511045) c171tlrl c171tlrr (by decide +kernel) c171tlrl_closed c171tlrr_closed
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202838152741) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trll.values = true := by
  decide +kernel
theorem c171trlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trlr.values = true := by
  decide +kernel
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337026231901) c171trll c171trlr (by decide +kernel) c171trll_closed c171trlr_closed
theorem c171trrl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trrl.values = true := by
  decide +kernel
theorem c171trrr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trrr.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986293644275) c171trrl c171trrr (by decide +kernel) c171trrl_closed c171trrr_closed
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281704875) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63002168925) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 731897537
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00010ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3300380320cc8ccd0f0430d3f3430e
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 731897557
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc800e3334fcd00c830e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 731897577
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30430df3f3ffc0007ff0f0f3f3000c3c30f3c3f3c
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf33003830e3f340320cc8cce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 731905217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc333ccc00e3f340320c3bff00307f3000c3c30f3c0ccd
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 3291913217
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00e30ccccd00c3c300304032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 4571913217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3303c800e303cccd00c80c100c3c30c307032
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8411913217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc30f0c380320038c333337ff00307f3000c3c30f3c0fcd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 10971913217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc30f0c380320038c333337ff00307f3000c3c30f3c0fcd
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 16091913217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf334cc100c3c300307cc1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc33f0c800ec03bc33
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 17371913217
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc330038c33f0fccf200cbc323334030f0c00c1f337cf2
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 22491913217
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc33f0c380320038c333337ff00307f3000c3c30f3c0fcd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 23771953217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320304cfd3ff7cf000c3c30fcc3ff0
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcc330c38cce3f38f33
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 731969257
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f30ff0ffc3c0cf3c03f000c3c3033c33f0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f73c13f07fc103070c13f33fccc0043c1
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8032c0c8332cff4ffd33f7cfd0ff7ffd
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3ce00380cec338c33
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 731969277
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7fcc03070c10f333cc00c3c30f030fcc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0cec338c333ccbf32c0c8332ccc800e
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 731969457
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380c100c3c300ff0cfd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 731969477
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccfce30cc30e00c800e3338cfd0ff00c1f3c0030f0c3f30ffc0ffd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 731977257
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f333fcc00c3c30f033001
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fdc0f70fdcf04fc1ff04cfd
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c188tll c188tlr
noncomputable def c188trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038f32fcc800ef0c833200cb03230cb332
noncomputable def c188trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188trl.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188trr.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 731977277
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f07ccc00c3c30f033fcc
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdff04cfdf3f73fd
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefcc800ec03b33230cbc320cc8f32
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc330f3b3ce30cccf3
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 731977457
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c010307cfc00c3c30f0f3ffc
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff7c3dcf04fc1ff04cfd
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38f32fcc8332fff4032c0cb332
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3383cecf38cf3
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 731977477
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcc03ce0c0ccf00e00038300efc03800320c3f403fd0030400303c0c0f0fc03f040f32
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 731985237
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4fc1ff043c13307cc1cf040c1cf33fccf333f0c03330cc0f330c1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3bc0e0c3b00efcc800e303b332f0c8332c0c8ffdfff403230c8f32
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3ff3b3ce3f3b0cefc380ce0f38c33
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 731985277
noncomputable def c193tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ea3bcdd7007ae21375caaeb884dd7007ade1375c01ea000dd72aba800375caaeb784dd72abade189c0aaeb79de702abae2779c0aaea01de7000000000180aaea00006000da8000180aaeb09de702abae2189c0
noncomputable def c193tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3d57784ef540068003bd5000f784ef54f558003bd5aaeb0c4278000000032015d56000ef56abacef09e0aaea3bc278007acef09e0aaeb0c4dd7007acef375caaeb3bcdd7007ac31375c01ea3bc278007ac3109e0
noncomputable def c193tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936296912732) c193tlll c193tllr
noncomputable def c193tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x21a48f57000040e5d5c0001038000431038200003bc0e080004ef038200080001038f55c313bd53d573bcef55755cef3bd53d563bcef54003e213bd53d57884ef55755e213bd55d563bcef55755c313bd5
noncomputable def c193tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7783601eb88620baabae21882e01eb78620b807ae27782eaaeb89de0baabade1882e01eb79de0b807ac27782eaaeb09de0b807a807782e00017862078000621881eaaea01de0baabade7782e
noncomputable def c193tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69695518) c193tlrl c193tlrr
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603597843413) c193tll c193tlr
noncomputable def c193trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3d5d0c41138f574ef044e5d5d3bc1138f570ef044e01eb0c216eaabac3085ba5d5c3bc113807acee85ba01ea3ba16eaaba8ee85ba01eb88216eaaba80085ba01eb78216eaabade085baaaeb88216eaabacee85ba
noncomputable def c193trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17558ef0c56000e3bc3158f558ef0c563d5d8861138f575e1844e5d5d7861139757621844e3d5d89dd138f575e7744e5d5d79dd138f57427744e3d5c01dd139757007744e5d5d09dd139757627744e
noncomputable def c193trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603972170830) c193trll c193trlr
noncomputable def c193trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d5601dea8d755c310aa33d5601dea8d755cef0aa35d563bc2a8cf55cef0aa33d570c42a8c0068000aa33d560002a8d7558000aa33d570c43158f55cef0c565d573bc3158003c310c565d570c43158f558ef0aa3
noncomputable def c193trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e218ac3000f89deb0c003de18ac3000f09deb0d755e218aa3000e01deb0c003de77ac35d577862a8d755e277aa33d577862a8d755de77aa35d5709dea8cf55de77aa33d5789dea8cf55e218aa3
noncomputable def c193trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053813078691) c193trrl c193trrr
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022299222) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883377594) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc431786313bde7784ee01de189cef31de7884ef09c3109de03bc00018000), (unpackWindows 7 3 5 0x155d407a800d5d567aac0038000), c193t⟩
theorem c193tlll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlll.values = true := by
  decide +kernel
theorem c193tllr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tllr.values = true := by
  decide +kernel
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936296912732) c193tlll c193tllr (by decide +kernel) c193tlll_closed c193tllr_closed
theorem c193tlrl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlrl.values = true := by
  decide +kernel
theorem c193tlrr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlrr.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69695518) c193tlrl c193tlrr (by decide +kernel) c193tlrl_closed c193tlrr_closed
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603597843413) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trll.values = true := by
  decide +kernel
theorem c193trlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trlr.values = true := by
  decide +kernel
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603972170830) c193trll c193trlr (by decide +kernel) c193trll_closed c193trlr_closed
theorem c193trrl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trrl.values = true := by
  decide +kernel
theorem c193trrr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trrr.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053813078691) c193trrl c193trrr (by decide +kernel) c193trrl_closed c193trrr_closed
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022299222) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883377594) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 731985337
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf330cc800e33f4ffd00c830e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 731985357
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf33003830e3ff40320cc80ce
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 731985377
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf33303830e00c83320038f0e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 731985437
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7ffc0307cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccfceff38f33fc3830e3c38c0e0cc800ef0383ce
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 731985457
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33d0c3f400c1fc0f7fc3d3ccc0f0fc000c0f0303f0c0fcfc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c330cfccfcce00f38303303038330e000c80f3200038f0ce
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 731985477
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc33f3fc038300e3c03803ce03cc830fd000c8f0fc000c0f03000304000e
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 731985537
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f38c3333cc00e33f40320cc80ce
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 731985557
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cccf300380320cc83ce33f7ffc0307c3c00c3c30f3f0ffd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 731985577
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf330c38cce00c833200383ce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8411993217
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30ccf330038ffd00c830e0307cf0ffc033000c3c30fcc0cfd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 16091993217
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e30cccfd00c3c300304032
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 17371993217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc333ccccce003830e3f38ffd0304cfdf3c0030f0c3f30ffc0032
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 18651993217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff003bcfd00c80c100c3c3033f4c33
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 3611841357
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e30cc0f200cb032c3c80c1cc04f01c00403003330cc0c070c1
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 4891841357
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0038c3303c8032c0cb0f203073013c070cc00c00cc0c070c1
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 16411841357
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c00ccc330301
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e30cc0f2c304032c0cb0f2
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1051897437
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc30e00c83320038c33
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1051985437
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03043fc03f0cfcf3f0ffc
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383323ff7ffd00c800e
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcefc383ce3f38c33
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 6171841577
noncomputable def c212tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03f000c00f0c3c33f0
noncomputable def c212tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07ffc0ff33fc3ff00c1
noncomputable def c212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c212tlll c212tllr
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbfc100cb032f0cbf32
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c212tll c212tlr
noncomputable def c212trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b0ce0f3bf0e0c3b30e3c380ce
noncomputable def c212trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c212trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c212trll c212trlr
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tlll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlll.values = true := by
  decide +kernel
theorem c212tllr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tllr.values = true := by
  decide +kernel
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c212tlll c212tllr (by decide +kernel) c212tlll_closed c212tllr_closed
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trll.values = true := by
  decide +kernel
theorem c212trlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trlr.values = true := by
  decide +kernel
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c212trll c212trlr (by decide +kernel) c212trll_closed c212trlr_closed
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 15131841577
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333fccce003830e30cc0c100cbf3c00c3c3c03f03f2
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 92689437
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3003830e0f340c1033403200f0cf03fc033000c0c303cc033c
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 92705437
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3003830e00c80cd0f343320cf0ff000f0f3000c0c3033c00c1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 92713437
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ff000f033c03c0cf000c0c303cc03f0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c0ce0f383030cc800e03343cd00c830e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 92769437
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0cf000c0c303cc03f0
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c380ce0f3833203f43fd00c800e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 92777437
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100f033c0304cf000c0c303cc0ff0
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0ce0f3800e0ff40320cc830e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 92785437
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 7772641497
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c833c1000c80cc10030430c10f304003c303c0ccf000cc00030300c0cc3030cc00c3c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c00c30033c3c033333830030cc0cc30e33038030e300383c320ccc8000e03038c0ce
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 20572641497
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800c10c3040fc1000f00f3c000c0c03000fc0c0fc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0cc30cf0f303f00f38300303cc8000e3003800c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21852641497
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c8fc100c83c1c304cc1cf0733cc0f033cc3c0030c0c333000f00c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccc303fc0c3300cf03c30c0ce0c3b30e0038332ccc8f32c03b0ce
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 14364689217
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00383cd00c830e0304cf03fc033000c0c303cc00cd
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 14364705217
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f00380320cc830e0334ff00304f3000c0c3033c03cd
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 14364713217
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0038303030c0cd00c0c300304032
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 14364769217
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00c10f04cf000c0c303cc03f0
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f380c300fc30e00c833200380ce
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 14364777217
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c103f4cf000c0c303cc0ff0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0ce0cc800e0c383ce
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 8412641237
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f0c0304cc1ccc30f000c30300cc0c0c
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc3b0ce03cf00e30c8f32003830e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21212641237
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100c8cc13c300c10f043f0cfc333000c3030c3c0c0c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffc3383cecf3830ecc3800e0cc8f32c0380ce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22492641237
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100c80c133043c1c3c0c0c00c3030ccc0f0c
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cec3380f3c03830e0cc8f32003b30e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 732665297
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf033c0c800e03cf0cdc3040cdf03003030c0c0c0304032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 732689297
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33043c0c003073ff0cf3c333f00c0333f30cccc03f3000cc00030cc0c33c300ccc330f0
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330ccccf33300cc030e03c38cc33000380032030c8c3cd03334cccd33f340c0e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 732689437
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e0c383cd3cf00c13334fcd
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 732705437
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8ccd3f3400e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 732745437
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e303bc0e0304cfd00c3c3030f0032
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 732769437
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300c800e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 732777437
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130f0f3c0307cf000c3c30fcc3ff0
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c380ce0f383320ff4ffd00c800e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 732785437
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc30e0f383323ff403200380c130f0f3cf3c0030f0c3f30ffc0cfd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 8412641477
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320304032f0c833c00c033030f0f3c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3c00ef3c8ff2ffc830e
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 21212641477
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8032f0c83fc00c0c3c3cf00c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fccceffc800e0c38fce
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 732689497
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cc00ef334032f0cc0c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part115

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def c242M : Machine 4 := unpackMachine4 732697497
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040c0d0f0f3fff00c0f00001ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc00f33f0cc0c0e3c0ccf333030c8ffcd000c8fccd0fc34f0cd3cf34000e
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 732705497
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c334303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc00f33c0ccfc333cccc0c0e0cc3800323cf34ffcd000383f0e
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 732745497
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30038c0ef038cfdf3f4c3c00c3c300304032
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 732785497
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3f3f4303c0f0f000c1ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33003cc3fce3c0ccfc33030380f0e000c80c320003833ce
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8476649217
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34cc13f04c0dccc30f000c30300cc00c1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc3b0ce03cf00e30c8f32003830e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 11036649217
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8fc13034f0dc3c00c100c3030ccc0cc1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc3b0ce03cf00e0cc8f32003830e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 12316649217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf003b00e0cccc0d00c80c100c30303304c32
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 21276649217
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d00c8fc133043c130343f0cfc333000c3030c3c00c1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ffc3383cecf3830ecc3800e0cc8f32c0380ce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 22556649217
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00c83c13f04c0dc3c00c100c3030ccc0cc1
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cec3380f3c03830e0cc8f32003b30e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 796729337
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe03ccc3d33f40323033c0c00c3c3000300c1
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 796729377
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320038c0e0304c3d00c3c30f030cfd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 796729537
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380f3003830e0338ffd00c8f3d0f04c3d33f4332
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 796729577
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38cce3f380323cf4cfd3ff400e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 796769437
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0320038cfdfff00c130f7cfd
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 2204641337
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf003b00e03cccc100c800c00c30300304c32
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 2204641537
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040320304cc10f070f000f333000c303003c033c
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cfc3380f3303c30ecc3800e0cc8f32c0380ce
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 15004697217
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010307cf000c3c30fcc3ff0
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc00e3f340320cc830e
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 15004705217
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c3803200380f33337ff00307f3000c3c30f3c0fcd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 15004745217
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0ef0380f333f403200c3c30030400e
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 15004777217
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f7cf000c3c30fcc3ff0
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0f380f330fc30e00c833200380ce
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 15004785217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc30e0cc800e0f38ffd0304cfdf3c0030f0c3f30ffc0032
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21404641397
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0f040320cc8ccc00c00f003300c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf3033833303ccc3f
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part115
