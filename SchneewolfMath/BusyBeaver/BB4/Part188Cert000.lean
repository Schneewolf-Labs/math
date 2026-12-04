import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c0M : Machine 4 := unpackMachine4 1280647257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c2003c0f100c000c00c40c2
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1344647277
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1408647277
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f03c400200c000c00c40c2
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1472647277
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1536647277
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1664647277
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1728647277
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f03c400200c000c00c40c2
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1792647277
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1856647277
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1984655277
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00083c200cc0f100c0c3000300cd
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1984663277
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3c200080c200cc0f1003400c00c0c3000c40cd
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1984679277
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03c40cd00c0c300030002
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1984695277
noncomputable def c12tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb72001e1552d050078a98e41401e2a60dc8007855401a00001431568000050c00000000601464800018054980000600d050078a98
noncomputable def c12tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb4140000c0b9c80f157a982a4000f6c4d05000030255a03c55ea4dc80f157a90000000ca060a30003c2501a03c55ea6dc80f157a9
noncomputable def c12tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3970697758036) c12tll c12tlr
noncomputable def c12trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe41401eed2b9ce62afe42341401eed2ad05007bb4a55b98abf908dce62afe42000d8abf90a0ab62afe4201b98abf90adce62afe42
noncomputable def c12trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ab000386f37383c560fedce0f1583fe7383c560fc06e0f1583f828c000120e0a9000060f000c000e05d56e0f1583f
noncomputable def c12tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3918352365922) c12trl c12trr
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c540018000), (unpackWindows 18 3 5 0x39ce5b9c3738ab7006e415682a5ce42dc81b9055a003439055a0a341505180030000), c12t⟩
theorem c12tll_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tll.values = true := by
  decide +kernel
theorem c12tlr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tlr.values = true := by
  decide +kernel
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3970697758036) c12tll c12tlr (by decide +kernel) c12tll_closed c12tlr_closed
theorem c12trl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12trl.values = true := by
  decide +kernel
theorem c12trr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12trr.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3918352365922) c12trl c12trr (by decide +kernel) c12trl_closed c12trr_closed
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1984711277
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080cdc33400230300f100c0c3000330f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c0f3c3cc0cfcf08fc2cc08f020f08033
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1984719277
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c033303ccc03c203f340002000cc00cd0003000f10cfc000300c0c030f00ffc003cd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1984735277
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c033033f3c2c0083c23f0b0fdc3c40fd303003030c000c03c4002
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1984791277
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00083c200cc0f100c0c3000300fd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 2051847277
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080ce00cc0f100c000c30c4002
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 2058247277
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033803303c400200c000c30c43c2
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 2061447277
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce00cc00f03c400200c000c30c43c2
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 2067847277
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd69c02d95134e500b6898369c02d95125a700b6544549c0001430ce500b6898000000006015470000180019c00014324e500b6898
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194c09caa0003cb933940000c0a4e50000302369c5b45aa65a716d16a90000000ca0406716d16a9549c5b45aa75a716d16a9
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1401367298689) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd39401e654b5ad5a2dd3a339401e654a4e5007995254b568b74e8dad5a2dd3a000d68b74e9ca95a2dd3a01b568b74ea5ad5a2dd3a
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ca9000376736b45b45cde5ad16d1737d6b45b45cdc06d16d1737728c000120dcaa0000717000c000dc5d52d16d1737
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3634884532826) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1967900351270) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xb62da200140018000), (unpackWindows 18 3 5 0x35ad4b5a36b4a96806d395472a5ad3a5a71b4e549c033b4e549ca3394e5180030000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1401367298689) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3634884532826) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1967900351270) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 2071047277
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x80331003c403f1003300031000c000f0000303031
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c000f00c3c00cf0003800ce0330803c203f080033
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 2077447277
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c43cc00c000c0330c31
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033c3ce0f0800e0338033
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 2083847277
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c033033c0fecf08fc2c3fb002c3c400230c40300030c0c03c43c2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 2090247277
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2000bc020f080f100c000c30c70f1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033f0feff08c3e03f8033
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 2093447277
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f133c4002c030c3100c303000300f1
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0cf0ffb3fe3f080fec3f8033
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 2099847277
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cc30c400c00c00f00fc00cc
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c033033c0fe00083c200f83fe
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 2103047277
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf00cc0cf03f83c200f83fe0fc4c3103c40cc00c000c0f30002
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 2106247277
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080fe00cc0f100c000c30c4002
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 2112647277
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c033cf08fc2c0cc00230080f100c000cc3c43c2
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 2176647277
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00ccc33f0cc00200c000c03c43c2
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 2311047277
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c000f0033c000e00f080fc2000cc0002003c403f1003300030003c0000c000c400c2
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 2349447277
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc70f1cf300f133c70ccc0300ccc3c0030c0c00f000303cc
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c0330ffb3fe00f83c2cf08fc203f8c33
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2368647277
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0803303c40300030002
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 2432647277
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08033003c00200c000c03c40c2
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 2496647277
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00f300fcc0ff30000803c2000c0000c003c40033
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 1408647297
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08003003c0f100c000c00c40c2
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 1472647297
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 1984655297
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200cc0f100c0c3000300cd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 1984663297
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03083c200cc0f1003400c00c0c3000c40cd
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1984679297
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08033003c0f100c0c3000300cd
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1984695297
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330c003c4030c0c033300c0cc303330cccc33030000c0303000cc0000c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333c0cf3003ccc0f3333cc03c2000cc0ccd00334c0cd33334c033
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1984703297
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc40331003c4000c000c03030003c000cc
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0033c00330330803c203f08000f
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1984711297
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc33430230300f100c0c3000330f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf03cf0f3033c0330f0b3c23f0b033
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 1984719297
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0330f343c20ccc0f103303cc3fc003030c0cf000300cd
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 1984735297
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc0cc0cf3f083c2cf0803303f40f1c3c400c00c0c3030330fd
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 1984775297
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0fd0f0800f03c40cc0f303f000c0c3000303f1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1984783297
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03303f43c2003c3cc03c400c00c0c3003303f1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1984791297
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c200cc0f100c0c3000300fd
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1984799297
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f103f70fd3333ccc00c0c3000300f1
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33fff3c03c0cf0fcf3f33f0bfc200ccff3
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 2051847297
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0ce00cc0f100c000c30c43c2
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 2058247297
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033803303c400200c000c30c43c2
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 2061447297
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0338033003c0f100c000c30c43c2
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 2071047297
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc40331003c400cc000c000f0000303031
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0033c003300f080fc200338000f
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 2077447297
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0cccff103c4cf10f3003000300cc30c43c2
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 2083847297
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc0cc0cfc3f8fc203f80330f080f1c3c4c0c00c000c30c73c2
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 2090247297
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bc020f080f100c000c30c70f1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033f0feff08c3e03f8033
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 2093447297
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f133c43c2c030c3100c303000300f1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc33f3fe03fb0fe0ff8033
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 2099847297
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc3c203f800f03c43cc30c400c00c03f003303f1
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 2103047297
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0330f080fe003cc3103c40cc00c000c0f303f1
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 2106247297
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe00cc0f100c000c30c43c2
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 2112647297
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3f08033c0ccc020f080f100c000cc3c73c2
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 2176647297
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33f0cc3c200c000c03c4033
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1408647377
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f03c400200c000c00c40c2
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1472647377
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1984655377
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00083c200cc0f100c0c3000300cd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 1984663377
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3c200080c200cc0f1003400c00c0c3000c40cd
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 1984679377
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03c40cd00c0c300030002
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1984695377
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3000f10ffc0000c00c3030f00f3c00330000c0303003cc033f0
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c003300ccc0f33000080c020033403cd03f3403c2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 1984719377
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c033303ccc03c203f340002000cc00cd0003000f10cfc000300c0c030f00ffc003cd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 1984791377
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00083c200cc0f100c0c3000300fd
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 2051847377
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080ce00cc0f100c000c30c4002
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 2058247377
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033803303c400200c000c30c43c2
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 2061447377
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce00cc00f03c400200c000c30c43c2
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 2067847377
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f1003c430f1033c4030c03c300f30000c00330000303031
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c003300ccc0f330033803ce000080c0200f080fce
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 2077447377
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c033303ccc0fce0033803ce000cc00020cfc43ff1003c400300003030310c3c403c2
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 2090247377
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2000b002f0080f100c000c30c70f1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cf033033c0fe3f0bfc230fb0fe
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2093447377
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083c233c4002c008c3103c400c00c3030c0330f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cf333f033303c0cf0ffb3fe3f080fec3f8033
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 2106247377
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080fe00cc0f100c000c30c4002
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2112647377
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00cf3c23f0b0333008002c0080f100c000cc3c43c2
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 2176647377
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00ccc33f0cc00200c000c03c43c2
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1472647397
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800303c40300030002
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 2058247397
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033803303c400200c000c30c43c2
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 2090247397
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bc020f080f100c000c30c70f1
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033f0feff08c3e03f8033
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 2112647397
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3f08033c0ccc020f080f100c000cc3c73c2
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2176647397
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33f0cc3c200c000c03c4033
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1280663437
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0cd03083c200c40f100c0c3000f000d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1287071437
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0c20f0800e00c40f100c0c3000f00cd
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1303071437
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0c20f0800e00c40f100c0c3000f00cd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 1280679437
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c2003c0f100c0c3000f00cd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 1280695437
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf033c3cf0c3cffc003cf0f3cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f080cf3f37ccd0f37fcd0337ffc03c43fc33f3cfc3ff0ccd
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1280703437
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc00f033c3cf00cc0f3000c0c30f0c3f30
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0cf0f3c00f0c3cf0f3f3c
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337c0d0c34f0d0fc400d00c433103c4c0d
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfff340c2f3343cd3f343c2
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1344711437
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c2030c0f100c0c3000f00cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 1408711437
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f0f08302030800303340f1003403c00c0c3000c4002
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1536711437
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2030c00f03c40cd00c0c3000f0302
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1664711437
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf000f10ffc0003c00cf030f00f3c00330000c0303003cc033f0
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0330c03c303f0c0f0200f080fcd0033403cd00c0800c3
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1792711437
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c2030c0f100c0c3000f00cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1856711437
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd03cf000f1030f03ff0000f0033c0f3c03f300c3c03c30000c030300ccc033f0
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf03f0c00cf0330c0f030030c03c30300c03c20000c030200f340fcd03c080303
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 2432711437
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c203cc0f100c0c3000f00cd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 2496711437
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30033c03c2003cc03f3003c400cd000c03030000f00302
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1344719437
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4303c003f000f0000c030303c0c0003c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0033c0fc20033430cd00f080303
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1408719437
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20c0c0f100c0c3000f00cd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1472719437
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c20c0c00f03c40cd00c0c3000f00c2
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1536719437
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c303030c00f03c40cd00c0c3000f03c2
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1664719437
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c3c0f3c033f00ffc033300fcc00c30000c030300f0c030f0
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c03c200c0c0f030333403cd03cf000f1003340fcd
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1728719437
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c000f00c3c0cfc030f00f3c03ff003cc003300ccc00c30000c030300f0c03f30
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0303c00cf03c0c03c200c0c000f03f340ccd00f340cf1030c400f10033400c2
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1792719437
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0300803c200c0c00f1000c03030000f000cd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 1856719437
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0033c0cfc03ff0000f03f300c3c03c30000c030300ccc03cf0
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0300c030303c0c0fcd00f080ccd003c400cd00f340003
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1984719437
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc00cf00f0803cd03f340333003c43ff0000f030f0000c030300cfc000cd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 2112719437
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0cd330bcc203c70f100c0c3000f00cd
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffccf00f033f3333f0bfc20cccf33
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 2368719437
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c0ffc0003c00cf03cf0000c030300c3c033f0
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00ccc0f330033c0fcd033c400cd00f3403c2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 2432719437
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c0f000fc003c400f0000c030303c0c0003c
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0033c0fc20c3340cc200f080333
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 2496719437
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4003c00cf00f3c0f3c033f0000c030300c3c03ff0
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03f303fcc00cf00ccc0f3300f340fcd00f080cf3
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1341543437
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40f1c3c7c3dc3f0c3c03f3c3000c0c3000f3c31
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3ffc233fb3c2f3f43c23f0bcfe
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1287151437
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033cfc20f0b3c2303b0fdc3c40fdc0c403030c003c03c4cc2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1309551437
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08c0e003c0f100c0c3000f00fd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1287159437
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0fd0f083ce00f00f100c303030c0cf1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1319159437
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4cf1f3c403c00c303030c00f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0ff03cffef3f43c20ffbffe
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1280775437
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfd0f080cf0fc40fd3ff3ffc03c4cfd
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1280783437
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cffdfff43c233f7cfd03c43f103f43fd
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1280791437
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03f43c200f003030c00f1
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1536799437
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20f0c0f100c0c3000f00fd
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1664799437
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0fc30033c03c2003f40ffd00f0c00f1000f00f3c0cfc000300c0c00f300ffc00cf1
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1728799437
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x35ea664067006bbe80000000ca058c600038ac7258000e2b12c600038ac051c01ad3718c8800048c726200012312c8800048c645200006000000000180339200006013148000180019c00012328e480038ac
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa0d77767631801ad91c0030d7a74f725801ad91c003006bd3ba39201ad91d2c6006b6470000bbe686800000653020000bd4cc098c880035a57262000d6952c880035a5000c35df2e40030003717
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648865701) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd7a1aee01ac0018000), (unpackWindows 12 3 5 0x28c6452c8b931051c03398c6258c725947240030000), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648865701) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1792799437
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf03c0803c200f0c00f1000c03030000f000fd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1856799437
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4003c030f00f3c0fcc033f0000c030300f0c03ff0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c00cf0000c0c03033f40ffd00f080f03
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 2176799437
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080fdc3f43c2c0f00f100c0c3000f30f1
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cff3ff083f3cfcfff3
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 2304799437
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xce4806badc726a000e2b00670d774ccab18000e2b00000d779986318000e2b135600038acab220001230067000048c63220001231914800018000000000600ce48000180ac520000601358800048c
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d5801ad91dc9a806b647631801ad91c0032ef3717000c01aeeeeac6006b64700017994c0935880035a500000194c098c880035a50000bbcca0406700035a5ab22000d6940030003717
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd775de601ac0018000), (unpackWindows 11 3 5 0xe4d5358d59163220339356558c631867240030000), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 2368799437
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19c01aeb7000000032817558000e2b18c600038acab18000e2b0cea80038acab220001230067000048c63220001231914800018000000000600ce48000180ac520000601d58800048c
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcea806b647000c35ddd3eac6006b647000c01aeeed8c6006b647755801ad91c00000653020000bbccc0aac880035a5019c000d6958c880035a57562000d6940030003717
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14121369) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1aee01ac0018000), (unpackWindows 10 3 5 0xceabab1ab22c6440673aacab18c6300030000), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14121369) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 2432799437
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf03f0830fd00f0803f3003c4303c003f0f030000c03030000f000fd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1283847457
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f080ce30c403000f00f1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1354247457
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033800303c400200c003c30c43c2
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1418247457
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0ce0f0800e000c0f1000803100c003c30c40c2
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1482247457
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033800303c400200c003c30c43c2
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1546247457
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033800303c400200c003c30c43c2
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1674247457
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033800303c400200c003c30c43c2
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1738247457
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0ce0f0800e000c0f1000803100c003c30c40c2
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1802247457
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033800303c400200c003c30c43c2
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1866247457
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033800303c400200c003c30c43c2
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2058247457
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033803303c400200c003c30c43c2
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2122247457
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0800230080f100c003c30c70f1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033f0ce3f0800e0338033
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 2186247457
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0cf033803330cc0020f08c3100c003c03c400e
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 2378247457
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e033803303c400200c003c30c43c2
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 2442247457
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380ce00cc0020308c3100c003c03c43c2
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 2506247457
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30033c00f300338003300fcc000200f083031000c0003c003c4000e
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1293447457
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0ce003c0f100c003c30c43c2
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1299847457
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f103cf03031003c4003c000c0033003cc0033c
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00f380fce0033c03c20f3c433f10ffc400ce
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1370247457
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080ce030c0f100c003c30c4302
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1498247457
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00380ce000c0020c08c3100c003c03c43c2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1562247457
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce030c00f03c430200c003c30c43c2
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1690247457
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f1003c430f1033c4033c03cf00f30000c00330000f03031
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0330c03c303f0c03ce03f3803c200c080f020033800c3
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1818247457
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080ce030c0f100c003c30c4302
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1882247457
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3020cfc43ff10c3c43f31003c43cf10f0c40f3c0c0c40c3c000c0003c00cf03331
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf03f0c00cf0330c0f030030c03c30300c0fce0000c0cce00f0800ce00f380303
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 2138247457
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c083c23008302cc0b0f10008c3100c003c03c7002
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc0cc0f3c3cc0cec33b00e3f0800e3038033
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 2202247457
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c083f020cc0b30f100c0b3302003c43031cc0c4003c000c0c030300f030f1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cfcc03cc3f30c03c00cf303ccc3ce003ccc0ce00f0800ce00f3803f3
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 2458247457
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f080ce03cc0f100c003c30c4302
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 2522247457
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30033c00ce003cc03f3003c40302000c0003c0c0c403c2
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1437447457
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0ce0c0c0f100c003c30c43c2
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1501447457
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce0c0c00f03c40c200c003c30c43c2
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1565447457
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c303030c00f03c43c200c003c30c40ce
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 1693447457
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c430f10f0c433310fcc4033c03cf0003c000c00c30030f03031
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c0fce00c0c0f03003380cce0cfc43ff100f0803ce
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 1757447457
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f10fcc400f10f0c43031030c4333100cf0003c030f00330000c00c3003cc00f3c
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0303c00cf03c0c0fce00c0c000f0333803c2003383ff10f3c433f10030803ce
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 1821447457
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f0800ce00c0c00f1000c0003c0c0c40c02
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 1885447457
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c43cf10ccc43f31003c40f3c0c0c40c3c000c0003c00cf03c31
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0300c030303c0c03ce03f3800ce0ffc403c2033380003
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 2077447457
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc00cf03f3800ce00f3803330ffc430f10cfc43031000c0003c003c403c2
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 2141447457
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bcc20f0b3c203c70f100c003c30c4cc2
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffccf00f033f333033b0ce0cccf33
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 2397447457
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1003c430f1033c40f3c000c0003c00cf03031
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00ccc0f330033c03ce0ffc403c2003380fce
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 2525447457
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc430f10f3c433f103cf03031000c0003c00cf000f1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03f303fcc00cf00ccc0f330033803ce03f380cf3
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1315847457
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f80cf0f080fe33f8c31f0c4c3c00c003cf0f00f1
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1386247457
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f003033c0feff08c3ec3fb3c2f0083c203c403000f0c31c3c4fc2
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1450247457
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc02030b0c230c40f100c003c00c70f1
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00c00f033c0fe3f0bfc230fb0fe
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1514247457
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2000bc020f080f100c003c30c70f1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f003033f0feff08c3e03f8003
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1578247457
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bc020f080f100c003c30c70f1
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f003033f0feff08c3e03f8003
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1770247457
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0cf33fbc3e03fbcfe0f080f1f008c3100c003cf0c4c3e
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1834247457
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003033c3c230f80fe03c4c0200c003c30c7c02
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1898247457
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0083c230f80f133c403c00c303030c7cf1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033fc03003cc0ffffb003f3f83fe3ff8c03
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 2090247457
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f033033c0feff08c3ec3fb3c2f0083c203c403000f0c31c3c4fc2
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2154247457
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02f0080f100c003c30c70f1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c0fe3f0bfc230fb0fe
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 2218247457
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0083c2cf080f100c003c30c70f1
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc33033f03330f80fec3f8c33
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 2410247457
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c7c020f080f100c003c30c4cf1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fffec0cc3fe03f8cfef3f8ffe
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 2474247457
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f008cc2f3080f100c003c30c70f1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cf00f033c0fe3f0bfc230fb0fe
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1325447457
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c70f133c703c00c303000f0c31
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc33c3fe3f080fec3fb3fe
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1331871457
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x64890004556861224001155a000060053df4801848044b2550061201d2c95401848044b54c0019201d2d5300000000000c0001920000090c00648044b54c0061201d2d530
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x61224001168b4061201154c250064807553094061201d54c250000000031404000014f7d71961224001d55a001920053c97c1922400001404019201154c25
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110539573777768) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64800053c9800003df5c602489680000445800002d58581a00019d2d58524001874b5614919224000568f4000644b561490006112d58524000000314602
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x61d2d54a1c00060000d2170001853df497c001844b5528761230001d2d5800002d5858621923000112d59848c00044b5619230001d2d59225a00001d76
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319244919119174) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 427198922578477) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x53df00075d2d544b5400110053c074b0112c00050000c0000), (unpackWindows 7 3 6 0x18018480192612246489000180000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110539573777768) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319244919119174) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 427198922578477) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
