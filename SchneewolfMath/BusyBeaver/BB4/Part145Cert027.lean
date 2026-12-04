import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2421M : Machine 4 := unpackMachine4 94788477
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00c0cc33c3300c030f00c3c0c00330000c0c030f00c0c330
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c7f0f1033c43cf10c3c730f1fcc333031003c4f0f1
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c2421tll c2421tlr
noncomputable def c2421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00e00c38c0f2f03c8c00ecc334c032ff3c7300d0c337c032
noncomputable def c2421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff00c3c03cf00cfc033c00ff003f0c383003cc00c0c03
noncomputable def c2421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c2421trl c2421trr
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421trl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421trl.values = true := by
  decide +kernel
theorem c2421trr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421trr.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c2421trl c2421trr (by decide +kernel) c2421trl_closed c2421trr_closed
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 158788477
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c403313c333f0ccf00c730f00c030f030000c330300c3c3f00c
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc337f3f130337c0cdfc3c433f1f0cc400f13c3c4f3f1
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc8ff32fccc80f320fcc83332cccc8c03230f37c3cdf00c8f332
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc03ff00c0c030f00f3c03f0c38f003f0038030e30c3bf003
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 222788477
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd300c830f1cc3c430cd3c0333031000c0f0300c03000f1
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00c0c030f00f3c0300c38c30e00cc8c332f0ccbc30e
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 414788477
noncomputable def c2424tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65ea01c62e117a80038b865ea000e2e117a80718b8000a0001030002ba4a40c0000000060107280001800000e9286000003a4a614
noncomputable def c2424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2e38bab24a8380037152a2e01bab240cb806eac92a0e0000a04000000328165ea38c62e117ac6318b865eb18c62e00004943281
noncomputable def c2424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1201129330872) c2424tll c2424tlr
noncomputable def c2424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15001ba478a8bc631755032f18c5d540540000382032e01c5d54a8b8e317552a2f18bab240cbc62eac92a2e01c5d540cb8e31755
noncomputable def c2424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x117494cc006462e95e000a374948c002c5d2523015038ba5780060e2e95e0018374aea805445d2baa0019174aea8054462e95e
noncomputable def c2424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22563072938) c2424trl c2424trr
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54641486537) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x117486e946311c6201c63170e2e00dce9280018000), (unpackWindows 7 3 5 0x65ca8b800c0150541c0028000), c2424t⟩
theorem c2424tll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tll.values = true := by
  decide +kernel
theorem c2424tlr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlr.values = true := by
  decide +kernel
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1201129330872) c2424tll c2424tlr (by decide +kernel) c2424tll_closed c2424tlr_closed
theorem c2424trl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trl.values = true := by
  decide +kernel
theorem c2424trr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trr.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22563072938) c2424trl c2424trr (by decide +kernel) c2424trl_closed c2424trr_closed
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54641486537) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 478788477
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e2c7495700788dd255c55623749570078ddd2bb001e2c74aec1558b1d2bb05563774aec00788dd2bb0000ac74ae80002ddd2ba055620001430000000018051ca0000600002800050c000a374ae815588dd2bb0
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22aaba578b98aaae9322e4003ba578b98aaa000e2e40003a4c7150000e95dc54003ba4c8b92a8e000dc5400000032810000e920a04aa3800028101e37749571558ddd255c8a8e0000a062a38003715
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466917791068) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf15498eaca3c5401bab2ab15006eaca0001263a478f15006e91eac5401ba4780004aee91e00012bb8e0ab15000038200012638e0a2aaba577458aaae931d14003ba5774501540000e08055006e91e
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1558ddd262b5562c7498ac078ddd262b556237498ac0028dd262b01e237498ac078b1d262b0000c74900cf154aee956ac552bba558f15498e9563c552bbab2ab154aeeacaac55263a5580005dd2403
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960651774666) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000654661) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d2bddd263a4374a577498e00dce9300018000), (unpackWindows 11 3 5 0x1155555880f1ac5478a805545472a8e001c0028000), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466917791068) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960651774666) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000654661) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 542788477
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38dd2ba1000f574ae84aa380037152a8e0000a040000003281000f2642e8407b806eac801eecabab20002800050c00000000601472800018001eee932b0007bbaaeac8
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1574900c0028dd262b0000caba4780003aae91e0001264100c0003a483820000e9320580550000382000e3755d74003d5d575d0000c820e08055006e91e
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016682333) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xabaa37564cad5d21ba52641d5732ae00dce9300018000), (unpackWindows 5 3 5 0xaa2a8e001c0028000), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016682333) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 862788477
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd300c8f0f1fc3c430cdfc0333031000c0f0300c03000f1
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc33ff0cc0c330f0cf3c3300c38c30e0ccc8f332fcccbc30e
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 1054788477
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x49632812a0e000dc54a8380002810000e82d8500004a4b6140000000ca04002800040c000b092d030000424b1800000000060107280001800001292c600002ca4b40c
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe8496cc0004a525b3000a374168c002c2525a3000b294968c006425292e0151294a4b80543a1292e015001ba0780060dd092e0151094a4b80064a5292e
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a5284a4e8486e8006e9497092c0018000), (unpackWindows 4 3 5 0x150541c0028000), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 1118788477
noncomputable def c2429tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d58b5d2b342a8e0000a040788dd2b34b562374acd0078b5d2b34b56200014300028dd2b24000000006014728000180000a0001430002b5d2b24
noncomputable def c2429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x236aba4d8b9000ee935d1636a80038b9000ee9362e4b6aba4d8b98a8e000dc540003a4d7150000000ca040003a492812a8e000dc54b6a80038b9
noncomputable def c2429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351406721) c2429tll c2429tlr
noncomputable def c2429trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b1b006eaca016d26bab2800049ae91e016c01bab28f1b006eaca000126b8e08055006e91e8daae935d140550000382ac540000e0ab15006e91e
noncomputable def c2429trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb562d749b6ed588dd26ab000ad749b6c078b5d26dbac6d26ba55800035d2483ac6d26bab2805b49ae9563c6d26ba5580028dd26ab
noncomputable def c2429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038117169866) c2429trl c2429trr
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784563754821) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd7486e949ae00dce9340018000), (unpackWindows 14 3 5 0x2b1b1e36016d1b54b6adab101e358a805545472a8e001c0028000), c2429t⟩
theorem c2429tll_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tll.values = true := by
  decide +kernel
theorem c2429tlr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tlr.values = true := by
  decide +kernel
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351406721) c2429tll c2429tlr (by decide +kernel) c2429tll_closed c2429tlr_closed
theorem c2429trl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trl.values = true := by
  decide +kernel
theorem c2429trr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trr.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038117169866) c2429trl c2429trr (by decide +kernel) c2429trl_closed c2429trr_closed
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784563754821) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 1182788477
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1540000e08003c9b0a25000f0a4a894003ca92a252a8e0000a040000003281000000006014728000180000a0001430aa38003715
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd26ab000126c120c000429248300012a4920c000361491e00014924e080003a4d816015401ba478000525491e
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56660866) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x292a361495250a486e949b000dce9340018000), (unpackWindows 4 3 5 0x154551c0028000), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56660866) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 110788477
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e330f03233340320cf8c3103c700c00c3c3030330f1
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 174788477
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c034c3100c3c303033c31
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330c33ec0c8c32f0cb33e
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 238788477
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c33ec0cb03eccf80f1c3c4c0c00c3c3030c4ccd
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 430788477
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c730c30c40f1c030c0c00c3c30003030c
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c33eccf8c0303c803e3334032c0cb03e
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 494788477
noncomputable def c2435tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e32ce7320078e739cc801e201e7320078e659cc801e23ce73200788f32cc801e32ccb320002800040c0000000060107280001802ae2000f320078e732cc8
noncomputable def c2435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28f32b5500012ccad54003cb39645000f9ce59140540072b55015601e5914003e6596450000000ca04a8380036150001994acf40038f39645
noncomputable def c2435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722494030465) c2435tll c2435tlr
noncomputable def c2435trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54006ca9e00012cb2a780004a5638200019958e080006656796000f2cca364003e7328d9015601ca364003e6528d9000e3cca3640540000382
noncomputable def c2435trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cb3295b001f9cca56c00acb39933002b9ce64cc0078f3295b016a01e64cc00ae659933000a39596880028f2caae2a2a000e4cc00a8f39933
noncomputable def c2435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108186270) c2435trl c2435trr
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108211029) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce732ce479ce65900f39cca5990f32cca401c80018000), (unpackWindows 6 3 5 0x5580a82a0e001c0028000), c2435t⟩
theorem c2435tll_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tll.values = true := by
  decide +kernel
theorem c2435tlr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tlr.values = true := by
  decide +kernel
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722494030465) c2435tll c2435tlr (by decide +kernel) c2435tll_closed c2435tlr_closed
theorem c2435trl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435trl.values = true := by
  decide +kernel
theorem c2435trr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435trr.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108186270) c2435trl c2435trr (by decide +kernel) c2435trl_closed c2435trr_closed
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108211029) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 558788477
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e330cccdc0c833e30c40f100c3c3030330f1
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 750788477
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3e33cf33ec0c833e3cf8ccd03c70f1f030030f0c0c0c30c7ccd
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 814788477
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030300f1
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cf33e30fbc3e0cf8f3e
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 878788477
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c303033c31
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cf33ef0cbc3e0cf8f3e
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 1134788477
noncomputable def c2440tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1fc3333031003c7f00c000c0f0300c030f0cc
noncomputable def c2440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd0c33730cd00f34c0cd0cfc4f3f1fcfc7c0cd
noncomputable def c2440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2440tll c2440tlr
noncomputable def c2440trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f32fccc80f320fccb3332300cbc0320ccc8f332
noncomputable def c2440trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf30330c3ccc33effccbc03e00cfbc33e
noncomputable def c2440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2440trl c2440trr
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2440t⟩
theorem c2440tll_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tll.values = true := by
  decide +kernel
theorem c2440tlr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tlr.values = true := by
  decide +kernel
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2440tll c2440tlr (by decide +kernel) c2440tll_closed c2440tlr_closed
theorem c2440trl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440trl.values = true := by
  decide +kernel
theorem c2440trr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440trr.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2440trl c2440trr (by decide +kernel) c2440trl_closed c2440trr_closed
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 126788477
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc830cdcc33700f1cc0c400f10c034c30c00c33030cc003000303c0c0000c0c0303031
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc33330c3cc30330f00c33030f0cc330cf8033ec0cf8003e003cb00f2c00f800c3
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 254788477
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30cc33e300c8033e0330c00f10c334300c000c0f030cc0c730cd
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 446788477
noncomputable def c2443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a0e0000a040003a2a614000128a9850002800040c000000006010728000180000128a8600002ca2a40c
noncomputable def c2443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2b294a514a8aba52945032ae94a514a8a8dd29450001150ca04a838003715032a01ba5140ca8dd2945
noncomputable def c2443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2443tll c2443tlr
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x129454cc002ca515230000e9454cc0064a528d60018e94a3580544a528d6000a374548c0060dd28d601512946aa80064a51aaa0150e946aa80540000382015001ba2780060dd1aaa0018e946aa80543a528d6
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54436112709) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x25293a521ba52945d288dd100dd28a80018000), (unpackWindows 5 3 5 0xc0150541c0028000), c2443t⟩
theorem c2443tll_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tll.values = true := by
  decide +kernel
theorem c2443tlr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tlr.values = true := by
  decide +kernel
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2443tll c2443tlr (by decide +kernel) c2443tll_closed c2443tlr_closed
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54436112709) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 510788477
noncomputable def c2444tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78ddd3bb0000b774ee800788dd3bb001e2c74eec00028dd3ba0000000006014728000180000a0001430002b1d3ba0
noncomputable def c2444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe9ddc54aa380037150000e9b1c54000000328101e2c74d570078ddd355c2a8e0000a040003a68281
noncomputable def c2444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32360969564) c2444tll c2444tlr
noncomputable def c2444trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4eee99e00013bb8e08055006e99e0001563a6780550000382000ee9de2e4003baac745000ee9ddd140004d8e382
noncomputable def c2444trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e377558ac0788dd562b01e2c7558ac0005dd34033c55563ab38f154eeeace0000c74d00c0028dd362b
noncomputable def c2444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036429748942) c2444trl c2444trr
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000786105) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d3bddd563aa3756ee9b1d31ba73bbaac7006e7558e9b00018000), (unpackWindows 6 3 5 0x7880aa2a8e001c0028000), c2444t⟩
theorem c2444tll_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tll.values = true := by
  decide +kernel
theorem c2444tlr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tlr.values = true := by
  decide +kernel
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32360969564) c2444tll c2444tlr (by decide +kernel) c2444tll_closed c2444tlr_closed
theorem c2444trl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444trl.values = true := by
  decide +kernel
theorem c2444trr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444trr.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036429748942) c2444trl c2444trr (by decide +kernel) c2444trl_closed c2444trr_closed
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000786105) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 766788477
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c032cc334c032cc0373031003c430cd3cc33f00c0cc30300c000c0f0303c033f30c
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3033ccf0f3fc3cc3cf30c3ccc33ef0cfbc03ef03c8c03e00cfb30f3
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 1086788477
noncomputable def c2446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cccffc0300c3c3300ff0000c0f03000fc03ff0
noncomputable def c2446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc3cf33f3cc03f3033ccff33003cc30f3333cc
noncomputable def c2446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c2446tlll c2446tllr
noncomputable def c2446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff10cfc4f3f103fc73031cff30ffccfff3000f1
noncomputable def c2446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc80f320fcc8cfcd0c33730cd03f34c032
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2446tlrl c2446tlrr
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2446tll c2446tlr
noncomputable def c2446trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfe303fbc0fe033f800fe00cf8c33ef0cfb00fe
noncomputable def c2446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffe03ffb0ffe33ff8c3fef33f803fec0ffbc3fe
noncomputable def c2446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c2446trll c2446trlr
noncomputable def c2446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3ff3cc03f330fcf3cf3fc3cc0cf30f3ccfcf3
noncomputable def c2446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcccff33cfcff3f303fcc3ff3
noncomputable def c2446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c2446trrl c2446trrr
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c2446t⟩
theorem c2446tlll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlll.values = true := by
  decide +kernel
theorem c2446tllr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tllr.values = true := by
  decide +kernel
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c2446tlll c2446tllr (by decide +kernel) c2446tlll_closed c2446tllr_closed
theorem c2446tlrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrl.values = true := by
  decide +kernel
theorem c2446tlrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrr.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2446tlrl c2446tlrr (by decide +kernel) c2446tlrl_closed c2446tlrr_closed
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trll.values = true := by
  decide +kernel
theorem c2446trlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trlr.values = true := by
  decide +kernel
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c2446trll c2446trlr (by decide +kernel) c2446trll_closed c2446trlr_closed
theorem c2446trrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrl.values = true := by
  decide +kernel
theorem c2446trrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrr.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c2446trrl c2446trrr (by decide +kernel) c2446trrl_closed c2446trrr_closed
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 1150788477
noncomputable def c2447tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e23756cd00788dd3b3401e2d74ecd00028dd3b24000000006014728000180000a0001430002b5d3b24
noncomputable def c2447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeeab62e40003aad715000ee9b62e4aa380037152a8e0000a0400000032810000e9a4a040003a6d715
noncomputable def c2447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32402922292) c2447tll c2447tlr
noncomputable def c2447trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16d56bab3805b006eace3c6c01bab38055006e99e01540000e080004dae382000156b8e0800055ae99e
noncomputable def c2447trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2d755b6c0788dd56db000ad755b6c0028dd36ab3c6c01bab58f1b55aead60000d74d20c0028dd56db
noncomputable def c2447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038129752782) c2447trl c2447trr
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001051973) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1aea8dd56ba6374ead7006e755ae9b40018000), (unpackWindows 6 3 5 0x7880aa2a8e001c0028000), c2447t⟩
theorem c2447tll_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tll.values = true := by
  decide +kernel
theorem c2447tlr_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tlr.values = true := by
  decide +kernel
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32402922292) c2447tll c2447tlr (by decide +kernel) c2447tll_closed c2447tlr_closed
theorem c2447trl_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447trl.values = true := by
  decide +kernel
theorem c2447trr_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447trr.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038129752782) c2447trl c2447trr (by decide +kernel) c2447trl_closed c2447trr_closed
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001051973) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 1214788477
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f203fc83fcd0f33433cd300c800f10c334300c000c0f030cc0c730cd
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30f3cf3cf303fcc0ffe33ff803fe30cf80f3e30ff80cf3
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 1285196477
noncomputable def c2449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03830f33343f1cfc703203c4ccc30c40f000c3c3030330f1
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2449t⟩
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  decide +kernel
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 1291596477
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00e0c3c032cfc4ccdc0cb0f130c40f13030030f0c00f033303f1
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 1304396477
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03830f33343f1cfc703203c4ccc30c40f000c3c3030330f1
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 1307596477
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f130c7c3103c4c0c33300f000c3c30c3c3ccc
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03830fcc3f03230c8ccd3fc7ff1f337c32
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 1320396477
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc0f830f33343f1cfc703203c4ccc30c40f000c3c3030330f1
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 1323596477
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f130c7c3103c4c0c33300f000c3c30c3c3ccc
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f03e0c3f30ff3370323fc7ff13334c32
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 1336396477
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1f330c3103c4c0cf0300f000c3c30c3c0ccc
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc0f830fcc3cccdf334ff10fc73f1ffc7032
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 1339596477
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf103c7ccc30c70f1f0330f03033c3000c303003c0ccc
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03f03e303c30f33cbccdc0cbc0d3fc7ff13337cf2
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 2561996477
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cccdc0c830f30c40f100c3c3030330f1
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 3841996477
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f03c8032c0c800f30340f1c3c4c0c00c3c3030c4ccd
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 5185996477
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f0323334032030cc3103c400c00c3c3030330f1
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 5249996477
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d303003100c0c30f0c0c31
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cf03030c30fc00c3033337032000f303
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 5505996477
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00c30cc3c3300c030f030000c0c030f00c00330
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c730310cc30f30cfcc3000f1
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c33730cd300cbfcf10f3c73cf13f3c7300d
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ff003c030f30c3f00c3f03cb00030030cc00f
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 5633996477
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f133c7cf1f030c3100c3c3030300f1
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0ffcc80c30ccb3323ccb0c3
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 5825996477
noncomputable def c2463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cccdc0c80f330c40f100c3c3030330f1
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2463t⟩
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  decide +kernel
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 5889996477
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f03cf03200cc00f30340f1c3c4c0c00c3c3030c4ccd
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 6273996477
noncomputable def c2465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f3f2c0c83f203cc0f1c3c4c0c00c3c3030c4ccd
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2465t⟩
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  decide +kernel
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 7809996477
noncomputable def c2466tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55e2d749aa00888dd253455e23749aa0088b5d26a80522d749aa00028dd26a802223749aa0002800050c00000000601472800018055e200014301488dd26a8
noncomputable def c2466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a4d7158aae000e2e400000032812a8e000dc562a3800371555e2d7494d0aa3800028155e237494d0088b5d25340522d7494d22a38000281
noncomputable def c2466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88195540276) c2466tll c2466tlr
noncomputable def c2466trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f15006ebca445526baf2af150000382445401baf2a915006ebca0028e935d162abba4d7450028e9362e62abba4d8b90010e935d140550000382
noncomputable def c2466trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x291549ae95fbc5526ba57c00049aea23000126ba94d11549ae95f445401ba47e915006e91fbc5526baf2800049ae403015401ba47ef15006e91f
noncomputable def c2466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823212952522) c2466trl c2466trr
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1134876857) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd7486e949ae00dce9340018000), (unpackWindows 14 3 5 0x22ab801455e20a44088de2aa45488a805500088a8e551c0028000), c2466t⟩
theorem c2466tll_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tll.values = true := by
  decide +kernel
theorem c2466tlr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tlr.values = true := by
  decide +kernel
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88195540276) c2466tll c2466tlr (by decide +kernel) c2466tll_closed c2466tlr_closed
theorem c2466trl_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466trl.values = true := by
  decide +kernel
theorem c2466trr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466trr.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823212952522) c2466trl c2466trr (by decide +kernel) c2466trl_closed c2466trr_closed
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1134876857) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 7873996477
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32d92812a8e000e054aa3800028157670dc3760002d9965640000000ca040028e167a8000bb859ea0002800050c0000000060147280001800001665b2815d98070dd8
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x442ccb5701550dc2ddc00059f040300110b3eb0805542cceda015401c2c7caae8e1b84d2abbb86e13408a8e1663d2aba385a6c4aaeee169b1022bb8598f40550000382
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70055957) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b86c70dee161c2d665a1b80070859f0b300018000), (unpackWindows 6 3 5 0xaae80aa0010551c0028000), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70055957) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 7937996477
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16667684aa3800381500010b3e054aa3800028100110b3334000dc2cc5640000000ca055fe8e739c057fa000e7015fe80739c0000a3859ea0000000018051ca0000600002800050c00373859ea15fece739c0
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d539c2dfc00442cfa4306d439c2dfc08a0e1663f000167c100c0550070b1f022938598fc1b50e16fb2dabf39ce1d40550000382dabe01ce1d76af8e70ed9dabf39c3b6400042cf86ddabe39ce1d41b54e16fb2
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757962628825) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9c2c385a7398e7300e739c07380070859f0b300018000), (unpackWindows 8 3 5 0xdabe006c1b500aa0010551c0028000), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757962628825) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 8065996477
noncomputable def c2469tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad749aa00028dd26a855623749aa15788dd26a8000a0001431578800050c0000000060147280001800000d720600002b5c850c
noncomputable def c2469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000dc562a380002810000000ca0400039032815562d7494d1578b5d253455e2d749aa15588dd253455e237494d0aa38000281
noncomputable def c2469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466921985704) c2469tll c2469tlr
noncomputable def c2469trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac5401baf280550000382bc540000e0805549aeaa28aaee9362e4aaaba4d7450000e935c562ab80038b92aaae9362e62abba4d745
noncomputable def c2469trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1549ae95fbc5401ba47c05549ae957ac5526ba57c055006e91fac5526baf2af1549aebca000126b900eb15006e91f
noncomputable def c2469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235453004746) c2469trl c2469trr
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351420181) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6ba4374a4d7006e749ad7200018000), (unpackWindows 11 3 5 0x1155caaaaaf1556378aab1500aa8a8e551c0028000), c2469t⟩
theorem c2469tll_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tll.values = true := by
  decide +kernel
theorem c2469tlr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tlr.values = true := by
  decide +kernel
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466921985704) c2469tll c2469tlr (by decide +kernel) c2469tll_closed c2469tlr_closed
theorem c2469trl_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469trl.values = true := by
  decide +kernel
theorem c2469trr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469trr.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235453004746) c2469trl c2469trr (by decide +kernel) c2469trl_closed c2469trr_closed
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351420181) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 8129996477
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35c8281000a3741aa0aa380002810000000ca04002c1ae9a0000000006014728000180000a0001430002ba6e9a0
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401ba07c00041ae4030000e9b900c0004dd37152a8e000dc540003a0d7150000d74dc540550000382
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81560193) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4dd36ba63741d3741ae00dce8340018000), (unpackWindows 4 3 5 0x154551c0028000), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81560193) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 8257996477
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106b900c055006e81f0000e42100c05500003820000842100c00035c84032a8e000dc54aa380002810000000ca04002800050c000000006014728000180000a3741aa00003a0d715
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdd0835c01b9d06b5c8721084200018000), (unpackWindows 4 3 5 0x154551c0028000), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 8385996477
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04004b6318d0001318c6340aa38000281000a3749aa0004ba4d8b8000000006014728000180000a0001430004c9b18d0
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55006e91f000126b920c0003634483000118d120c0004631a250000e935c5400049b1a250000d8c68940550000382
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083978517) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ba518c5b18c9b100dce9340018000), (unpackWindows 4 3 5 0x154551c0028000), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083978517) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 8449996477
noncomputable def c2473tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5d26a80262d749aa00028dd26a802623749aa15788dd26a8000a0001431578800050c0000000060147280001800000d750600002b5d450c
noncomputable def c2473tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a8e000dc5400000032810000ea0ca04aa3800371555e2d7494d0aa38000281026237494d15788dd25340262d7494d22a38000281
noncomputable def c2473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1475511920296) c2473tll c2473tlr
noncomputable def c2473trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1315006ebcabc5401baf2a2abba4d74501540000e0af1500003828aaee9362e4004ba4d7458aae000e2e4004ba4d8b92aaee9362e4aabba4d745
noncomputable def c2473trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc5526ba57c00049aea27015526ba57d31549ae95f015401ba47d315006e91fbc5526baf2805549aebd2000126b920ef15006e91f
noncomputable def c2473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311384464330) c2473trl c2473trr
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61134613) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6ba8d7486e949ae00dce9340018000), (unpackWindows 12 3 5 0x8aae555d5788131bc5498a805500098a8e551c0028000), c2473t⟩
theorem c2473tll_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tll.values = true := by
  decide +kernel
theorem c2473tlr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tlr.values = true := by
  decide +kernel
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1475511920296) c2473tll c2473tlr (by decide +kernel) c2473tll_closed c2473tlr_closed
theorem c2473trl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473trl.values = true := by
  decide +kernel
theorem c2473trr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473trr.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311384464330) c2473trl c2473trr (by decide +kernel) c2473trl_closed c2473trr_closed
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61134613) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
