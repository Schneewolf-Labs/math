import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c0M : Machine 4 := unpackMachine4 435864677
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb0030334c0200f80fc03040f000c0c3000f03c1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 24704672677
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c10334c023cc003c00c0c300cc033c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff0c3c00f303030ccc3
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1664688677
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc80400055d120122e48aba3a2cbb22ae5c45cb40001792cb922ae8e800088ab97125a58008a985c98000328000022ae89000000000600002000058c01160022a608bb22ae5c4
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b90008657b2e4002195c8b30000403011604564e9765811593ad2cc000100d765d5d1b4901160000c0acb90019d315cb40455cb48b90019d3101175746d265a58000302
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 538007341) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22a8ab80040000), (unpackWindows 10 3 5 0x172d597622ed65c88b94b4b5d96022c0020000), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 538007341) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 2944688677
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc0c3300ccc00330000c03030cc0c30330
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330700c103307000100cf3033c30cf000c1
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c3tll c3tlr
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c3cc0033003c3cc20c30b30c2cf308cccd033370ccdc03343cc1cf30400cd303343002
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 4224688677
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cd33040cd030433cccf30c100f33303cc0c3000c30300cc303c
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30fc30f303030c00fc00ccc2000cf0230083020308303
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 5504688677
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1330733cc0f033c03073303cc0c3000c30300cc003c
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30fcc0c0c3c30c003c00cf02c334c023308303
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 8064688677
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f0033c08cc2cc0c0cd0cf00c13cc003030c033000f0c02
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 9344688677
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30040c1c0f033cccf33303cc0c3000c30300cc003c
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3f003cc0f0c33008f0233040cdc334cc2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 10624688677
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f0033c08cc2cc0c0cd0cf00c13cc003030c033000f0c02
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 11904688677
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433c0304f3000c0c300cc003c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03cc033c08cc2c00f303
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 14464688677
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc80574683339e85d1a00667a1746ce739e8011799eaf40045833abd05d1b99ce7a00026aee5c45d1a000328000222ee5c40001abba24000000001800008000163000022ee89001160022e60045ce7abd0
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22e80ce9b7c8ba4e7a6df22e999e9b7c8b3000040301173d5e8e8045e757a3a22e80021b7c045800030222e80ccf4d48ba0019d3522e939cf4d4002011772d00093d5dcb4002675772d22e999cf4d40458117a3a
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98374145) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x19d667a9cf400673abcf57022e0ccf339ce73d5dc8bb80040000), (unpackWindows 4 3 5 0x22e8022c0020000), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98374145) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 15744688677
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c10030430c130cf0c03c00cf33001cccc003300ccc03030000c0c030cc0c0003c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300fcc33fcf30b30c20f308c003cc008cccd0c008c0cdcf30400cd0333430c2
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 17024688677
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30703c0cf333cccc0f3000c0c300cc003c
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff303c30f03f3c08cc203370cd300b003
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 18304688677
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc10cf333c0304f3000f033000c0c30ccc303c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f3c0f0c3330f003300cf02c334c02330b303
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 20864688677
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f3403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c08cc23f0b0c3
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 22144688677
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30703c0cf333cccc0f3000c0c300cc003c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff303c30f03f3c08cc203370cd300b003
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 23424688677
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff0c3c0ff0033c08cc2cc0c0cd0cf00c13cc003030c033000f0c02
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 24704688677
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433c0304f3000c0c300cc003c
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0ff3033c08cc2c00f0c3
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 387896677
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc0703c03f30fc03c30f000c303030c003c
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0cdc334c020f073c103070c13304fc1
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 391096677
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070fcc004301c3c003c00c0c3003c00fc
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f0cd3008c0ecf04fc103070c10f040cd
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 394296677
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0103f30fc0c070f000f0c3000c303003c303c
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003c008c023038fc103343c1c304cc1cf070cd
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 397496677
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030f040cd30080fc0c040f000c0c3000f00c1
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 403896677
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030f040cd30080fc0c040f000c0c3000f00c1
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 407096677
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b00303343c10034c020c040fc00040f000c0c3000f00c1
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 410296677
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303800330080cd000800e03040fc0c040f000c0c3000f03c1
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 423096677
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0040301f00f000fcf03f000f0f03c03030000c3c030cc0c0003c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303e3000c3002cc008303e3cf0400cd00304f0c100f07c0cd
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 435896677
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb0030f040cd30080fc0c040f000c0c3000f00c1
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 439096677
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb0030f040cd30080fc0c040f000c0c3000f00c1
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1664704677
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5eb80455cb4000565520100080455cb57ae00005e422ec8ac9752cbb22b25d40000000c806cbd22b2ac000008acab008bd22b2ac0d7160022a600000000180000800016300458008a985e98000328000222b25d4
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb2f4002195d7a8011593b22f4002195f8b30000403b2f48aba1c88b30000403002004564ed7658115d4a00008aba0480458115d4a01160000c0acbd0019e3101175956da5765d655b69d7160000c088bd22ae872
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600490221105) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22a8ac80040000), (unpackWindows 10 3 5 0x17ae597a22f565d88bb6b8b5d96022c0020000), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600490221105) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 2944704677
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc0cf03330cccc0003c00cc30330000c03030cc0c0c330
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03343cc1cf30400cd033070cc1c000400c1c0304ccc1
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc308c3020cc0b33020c0080302033370ccd333370302
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3f0cc33330cc00fc030cc0c3cf308c0030030c0cc3
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 4224704677
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x80cdc3370c1ccf00c1330703c3cc003c0cc0030c0c0c30ccc033c
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30fc30f303030c00fc00ccc2000cf020c0b3020308303
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 5504704677
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33040cd030433cccf30c100f33303cc0c3000c30300cc303c
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc3c0c30c0f303c30ccc2000f30230083023c0b003
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 8064704677
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c10334f3000c0c300cc003c
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03f3033c08cc2c00c0c3
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 9344704677
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c30733cc0f033c30073303cc0c3000c30300cc003c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc3c0c3c00f303c30f3023c08c0203370cd0c08cc2
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 10624704677
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c10334f3000c0c300cc003c
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03f3033c08cc2c00c0c3
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 11904704677
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c10334f3000c0c300cc003c
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f030f0c3c03cc033c08cc2c00f303
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 14464704677
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17a6e739cc800012acab017a68019cc85e9a0ce73217a68000ca000000000600002000058c01160022a6000022b2ac0
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22f400678d4002011572d00099955cb4000000320100092ac97500458332ad801179ccab600005655201
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 573253076) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1179cf2da8045e655d4a01160cf2da80004aae81222f59ce78d4045800030200008aba0480458115d4a
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22ed9ce65cc8bb001997322ec0ce65cc8bd03326d7002004564ec008665593b22f40021b5c8bd67326d7
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597805761539) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600493497909) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce419c8019ccaa0457399033295648ac80040000), (unpackWindows 4 3 5 0x22f4022c0020000), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 573253076) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597805761539) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600493497909) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 15744704677
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03c0ccc33330000f33030000c0c0300c0c00330
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3340cc1cf30430c130cf330010030730c1
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c20cc0b33020c30b300203334cccd0c0080302
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcccc3300fcc0c3cf308c0030030c0cc3
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 17024704677
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc10cf333c0304f3000f033000c0c30ccc303c
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33fcc0c0c3c30cf023308302c334c02cc0b003
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 18304704677
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc30733c0304cc1c0f0f3000f033000c0c30ccc033c
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccff0c33c0c0c3330f003300cf020c0b302330b303
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 20864704677
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc020c080cd0cf00c10f34cf03fc033000c0c303cc003c
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcf0f03fccfc0c3c30f0033308fc2cc0c3c3
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 22144704677
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc10cf333c0304f3000f033000c0c30ccc303c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33fcc0c0c3c30cf023308302c334c02cc0b003
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 23424704677
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c10334f3000c0c300cc003c
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff0c3c0ff3033c08cc2c00c0c3
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 24704704677
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c10334f3000c0c300cc003c
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff3033c08cc2c00c0c3
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 384712677
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd000f00c3c003043c30000c03030030c03330
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc300c0cc3033030cc0030c0083c020cc08cc03
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 24704752677
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2c00cf0203f4c02330803c0cf033000c0c303cc00c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffccfcf3f03fcfc3c0fc3c3c30ccc3cf0cc3f
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 387968677
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc03070fcc0f00fc0ff33f03fc0c3000c30300fc003c
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec00cc0ecff4c0233380fdc3f73c133043c13f043fd
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 391168677
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300103043fc03f30fccff33f03fc0cf000c0c300fc003c
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec00cc0ecff4c0233380fdc3f4fc10f073c1c0f43fd
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 394368677
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc003cc0f03f000c303030c33f0
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c10ff33fc0304cc1
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c020038002c3f43fdcff7002
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfce000c3ce033b0ce333b3ce
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 407168677
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf403c103f0403fc003f00cfc00304003c033c003f00ccc000300c0c03c30003c00c3c
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3330cc3033030cc0030c3383cce3300c3c0e0cc08300e0c008033d003f40cfd0f008330e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 410368677
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd033f400c1030f003fc03f04333000fc00c30000c030300f0c0003c
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030cccc33300c030330c0c30ce0f3383302030083c0200c38c003
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 419968677
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff003cf0f3c3000c0c300fc00fc
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00333fbcfe3ffbc0230fbcfd03f4cfd300bc3e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 423168677
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c03f0ff0ffc003cf0c03f000c303030c33f0
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1cff0ffc33f3cfc0ff3ffc
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfdff07c3d0f073c13f040fd
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcfe3ffbffe30fbc3e3ff7ffd3008cfe
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 426368677
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc0fc003c00c0c30f0c00fc
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00ccfef3f8ffef008c3e33f7cfd300bc3e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 435968677
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffb00330f80fd3008cfe03040fc0ff03f000c0c3000f03c1
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 439168677
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333f8ffe30080fd0ff4c3e03040fc0ff03f000c0c3000f03c1
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 387976677
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc030403c00c303030c303c
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0230380fd0f073c13f070fd
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 391176677
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0230380fdcf04fc1c3f70c1c0040c103f003030c003cc3f03c1
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 394376677
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33070fc03070c100f303c00c303030c00fc
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033008c0e000f0fdcf04fc103f7002
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 397576677
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd3008c0e03f00c100c0c3000f03c1
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 403976677
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd3008c0e03f00c100c0c3000f03c1
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 407176677
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c03d03f4c0203f00c100c0c3000f03c1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 410376677
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c00e0008c0230380c10f0403c00c0c3003f00fd
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 419976677
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f40c10ff3ffc0f07c3c03f3c3000c0c3000f3cfc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00333fbcfe3ffbc0230fbffd0ff4ffd300bc3e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 423176677
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf04cc1f3040c1cff3c01c3070fcc0f00fcf0c0030c0c0c3000f03fc
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfe3ff8c023ff7ffd30f83fd33f7cfd03f4fc1ff07c3dc3f73fd
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 426376677
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c10f040fd00f00fc00c0c30f0c03fc
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00ccfef3f8ffef008c3e3ff7ffd300bc3e
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 435976677
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd3008c3e03f00c100c0c3000f03c1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 439176677
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd3008c3e03f00c100c0c3000f03c1
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1664784677
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30083c2c00c0c100c0c3000f00fd
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 2944784677
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3c230080c2c00c0c100f403c00c0c3000040fd
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 5504784677
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2000f00303040fd00c0c3000f0c02
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 8064784677
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cf00c103f4f3000c0c300cc003c
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f30333083c2c00f0c3
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 10624784677
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080c103f4c023cc003c00c0c300cc033c
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f00fcc3f30333083c2c00c0c3
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 11904784677
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0203040fd300803c00c0c303cc033c
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f00fcc3c3030f0b003300f303
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 23424784677
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30083c2c00c0c100c0c3000f00fd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 24704784677
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f08f0203f4c02330803c0cf033000c0c303cc00c1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3ff3c33f0ccc3cc0f0c30f0f03f
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1664792677
noncomputable def c76tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33cc03f30cfcc00f30000c03030cc0c30f30
noncomputable def c76tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333040cc1c330400c103cf30f3c33cf300c1
noncomputable def c76tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196668) c76tll c76tlr
noncomputable def c76trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c2c33f4ccfd0c008c0fdcf30400fdc03f40cfd
noncomputable def c76trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333f33c33033cc3c33000c03c3c0f0c33c3
noncomputable def c76tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c76trl c76trr
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c76t⟩
theorem c76tll_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tll.values = true := by
  decide +kernel
theorem c76tlr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tlr.values = true := by
  decide +kernel
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196668) c76tll c76tlr (by decide +kernel) c76tll_closed c76tlr_closed
theorem c76trl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trl.values = true := by
  decide +kernel
theorem c76trr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76trr.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c76trl c76trr (by decide +kernel) c76trl_closed c76trr_closed
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 2944792677
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8dc55eb576900086d50000000c8040003e0320100080455eb40458008a98011686e2b60002000058c0000000060000055f0180000957c1630045e1b8ad8
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb010dc4b22ecdc3712c00062af81322ec04564fc8bb371593f01178abed088b300004035da586e1b54045800030201168abed0800022af813
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608769046229) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x186e10dc3715022b57c3157a2af6e1a04340040000), (unpackWindows 4 3 5 0x22ec022c0020000), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608769046229) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 5504792677
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3cc003cc0f033000c303030c3330
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308c023c080fd03070c133070fd
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0f303000f0030c0c0c3
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 8064792677
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c103f4c023cc003c00c0c300cc033c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc30c3c33f0b003cc0f3c3
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 10624792677
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c103f4c023cc003c00c0c300cc033c
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc30c3c33f0b003cc0f3c3
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 11904792677
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080c103f4c023cc003c00c0c300cc033c
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3c3c03f30f3c0f0c3c00cc03cc0c3c3
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 15744792677
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc0ff0cf0800fd0c008c003033040f3c003040f30000c03030000f3303d
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 18304792677
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf0f3cf0f303c30f033cfcc33303cc3c3000c0c300cc003c
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02330bc02f3f4c023c080fdc3f4cc103070c1f304cfd
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3f30f0c3330c3c33c0fc03cc0f0033f0bfc2300ff03
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcf3ffcffc3fc0fcc3fccff0ff
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 20864792677
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4c020cf00c103f4cf03fc033000c0c303cc003c
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fcc0f0c33308fc2c00c3c3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 23424792677
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c103f4c023cc003c00c0c300cc033c
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffc30c3c33f0b003cc0f3c3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 24704792677
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080c103f4c023cc003c00c0c300cc033c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcfc3c0ff33f330c3c3c00f303c30f3c3
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 8256640677
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc03030403000f0c02
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 9536640677
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c0c100c003c0004c02
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 10816640677
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000f003300c00200c003c0304c02
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 14656688677
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x117dafb36004583becd801163afb36000223be5cc011601fb360045d6becd80009ecb973000023be9905d9a0003a80002000058c0000000060176680001800001ecba64000203be5cc
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77d320100083f65cb400000032015d9a0076be1766811daf80001974c805766f6b5af85d9a0ed6be17668eb5af85d9a000ebe17668075af85d9b5ad6be1766a3b5af8
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461607144) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x458fd9b3a01175f66ce8002011df4522ec8ed7cd48bb001df3501160000c088bb56b5f3522eddad7cd48bb0075f350009df65cb48bb0003f3522ec3ad7cd48bb03b5f35
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bb00006f722ec0021bdc8bb03be6e722ed5af9b9c8bb76be6e722ec8ef9b9c002011a8af22ec01f9b9c8b3000040301160076de8045811db7a0116002346c8bb0ebe6e7
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18781936442) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 628987693) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x23be077ddafab5f0ebe00fc047400ef7d9afb23f651da83b5ed6b5ad475a8075f65c00200018000), (unpackWindows 4 3 5 0x22ec022c0020000), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461607144) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18781936442) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 628987693) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 14656704677
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0800030f0080ccd0c008030200304003c030f03c30000c030300ccc000cd
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cc30030cc0c33330c030330c0ccc030c00c0c030f00c3303
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 14656792677
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0083f02003f40cfd0c008003c030f03c30000c030300fcc000c1
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0fc0c03c330f0c3c0303c0c0c033000c30033300ccf03
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 21063040677
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f400231268bd0008c490000000c8068bd224d7c05ea0000177000049af201a2e889356f0002224d5bc22e889356f0000224d79000000000600002000058c5eb00002e808bd224d7c0
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x201126af5ea00449abc045800891b22cc000100e0b30000403d416002246f50580003020116044b4d9745c9afa69a2f4005e184045c9afa6901160000c097458112d36
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600490211425) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22489340040000), (unpackWindows 10 3 5 0x28bd117aa2e845d17a82e8bd416022c0020000), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600490211425) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 21066240677
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003000ff00030c008300e3000c00c100f04003c000c000f0003f0c002
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 21069440677
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303b00303f00c100c00f000f03c1
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 21075840677
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303b00303f00c100c00f000f03c1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 21082240677
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c03f000c00e303b00300080c10f0403c00c00f003f0c02
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 21085440677
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02303b00303f00c100c00f000f03c1
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 21098240677
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f3f00c10f040fc00c00f000f0cfc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0330fbc3ec00fc03
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 21101440677
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0330fb003f00c0c10f0403c00c00f003f0c02
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 21107840677
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0230fb00303f00c100c00f000f03c1
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 21114240677
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c10f04c0200f00fc00c00f00fc03fc
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff300c03f03fcffe03f8cfe0ffb003
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 21117440677
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043fc030403c00c00f00fc00fc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff00330f8cfe3ff8c03
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 22336640677
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc00cc03030403000f0c02
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 23616640677
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0200c003c03040c2
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 755864677
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc03070f000c0c3003c003c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03e30fb0cdcf04fc10334c02
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 3264688677
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10030700c130cf0033cc0cf30001cccc0c3300ccc00330000c33030c0cc0003c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30f300ccc00f0f30830c2cc30b3cc2333340ccdc33373cc1333043cc1303343002
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 4544688677
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf03330cccc0003c00cc30330000c03030cc0c0c330
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03343cc1cf30400cd033070cc130cf000c1c0304ccc1
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30800c2c030830c20000b0002033370ccd333343002
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0003cc00f00c3c0033c33083cc2cf308c033
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 5824688677
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c00cf0f3300ccc33330000f3033030cc33030000c0303000cc3c330
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf304fcc133307ccc10f30700c103304333c30cf3c33c003070cc1
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc30830020f3373ccd3c00b0ccd33337c0cdc0334c0cd03337cccd
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3fc30fc33ccc00ff003cc033f00ccfcc20f30b3cc2c00cf00f3
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 8384688677
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x320100015744804045d98cac800096ab9710045b18cac801163b32b200005aae890011601daa60002000058c0000000060166480001800000caba24000232ae5c4
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e43b3195c8b9007665722cc000120c8b9318c65722e5663195c045b19593a011766564e80020ed572d0008c655cb4002599572d01160000c080458ed593a
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597805775653) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1d876ad995632b6ab99570eccb318c6300018000), (unpackWindows 4 3 5 0x11645980020000), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597805775653) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 9664688677
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3043c01cf004300100cf0c33ccc004003c0ccc3333000cc00030300c3303030cc0c03c
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c3cc0333003c3cc20c30b30c2cf308300203334cccdcf30730c1033043cc1303373002
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 10944688677
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x83d5dcb40005dd120122cc000f49578ece739e85e3a01ce7a178e8e739e80000000c804045ce7abe00009abb97100458e7abe00001abba240000000018059920000600002000058c011601eae6178e80039e8
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8ba4e7a65f22e801e997c8ba0e7a65f22f039ebacc8b3000048322f001ebacc8bc4e7aeb301163d331480458f57a3a01173d5e8e88bc4e73d7522f001cf5d48bc0e73d7501160000c08045cf4cc52
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 620066605) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e873d007a9eae3d5e7398e7300e7abb80018000), (unpackWindows 5 3 5 0x1178011645980020000), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 620066605) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 12224688677
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc130334003c00cf000c100cc03330000c330303c0c0f330
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c30330f0ccc00f0c3083cc2033343ccd0c008c033
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
