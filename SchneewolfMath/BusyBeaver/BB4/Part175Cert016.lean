import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c968M : Machine 4 := unpackMachine4 9189501217
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c4fc31fc0c40c310f0c43031cc0c4f030000c33030000c4f031
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c037f00df0034300dcc03400f100034f3310ccc73331fccc4c00d
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c83332f00c830323c0c830cdcc334c0cd30c37c30df0334c032
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c3fc03cf003fc00cf0c3f00f8303efccc8f0f2fc3cb3003
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 10469501217
noncomputable def c969tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28003a1d2b5c000e874000515051500003a28a040004150515000001d1455b798000ca00000000ca05ae380001800000000060005380001806ba600032800002a0a281
noncomputable def c969tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735d9a2a0d6ed7668a835bb6ea82a0d4002e68a8352b5d9a2a0d6ed72a0a8352b6ea82a0d4ad72a0a835bb5c000e874002aa0a835735ca82a0d5cdbaa0a835
noncomputable def c969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981858986525) c969tlll c969tllr
noncomputable def c969tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x568334bb96b9a0cd2ee5ae68074bb96ddb4542ee40568074bb96dda01d2ee5b76c150bb9015b4542ee4056c150bb9736f9a2a0d6edbe68a8356b9b0542ee5ae6d150bb9
noncomputable def c969tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9b4541575b76d15055d6b9b0541575b76c15055d015b4541575cdb8019a4dbb6e0066936ed70019a4d2b5c0066935cd70019a4d2b6e0066934056c15055d
noncomputable def c969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887238835129) c969tlrl c969tlrr
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746223872053) c969tll c969tlr
noncomputable def c969trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xad703346aa735c0cd1aa9cd751506aa000b4541aa8ad751506aa000a01d1aa8002c1506aa2b5d0541aa8002800038e6b9a0cd1575b76833455d2b5c0000e39cd741506aa
noncomputable def c969trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735d9a29b0aed7668a6c22b6ea829b09cdbaa0a6c2bb6ea829b0aedb80089b6735ca829b08adb80089b6735c00226daed700089b6736e00226daed72a0a6c2
noncomputable def c969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908425654) c969trll c969trlr
noncomputable def c969trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b76800040f6b9b0541caeedb80196d22b6e0065b49cdb80196d2735c0000f9aedb80036d2735c0065b48adb80036d2736f9a29b0aedbe68a6c2736e000db4aed700196d2
noncomputable def c969trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9a000119db7680004676b9b9a29d0c05680037536b9a0065d4c056aa0a7436b9aa829d0dae6833472b6b9b4541cadb76d15072b6dda0cd1cac056e68a743
noncomputable def c969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887303960363) c969trrl c969trrr
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746223871682) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23223027037) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x19066801d28a84150cd14a8280018000), (unpackWindows 11 3 5 0x176ddcdb95b7bb5ce6b8ad736ed6b9a02b40028000), c969t⟩
theorem c969tlll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlll.values = true := by
  decide +kernel
theorem c969tllr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tllr.values = true := by
  decide +kernel
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981858986525) c969tlll c969tllr (by decide +kernel) c969tlll_closed c969tllr_closed
theorem c969tlrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrl.values = true := by
  decide +kernel
theorem c969tlrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlrr.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887238835129) c969tlrl c969tlrr (by decide +kernel) c969tlrl_closed c969tlrr_closed
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746223872053) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trll.values = true := by
  decide +kernel
theorem c969trlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trlr.values = true := by
  decide +kernel
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908425654) c969trll c969trlr (by decide +kernel) c969trll_closed c969trlr_closed
theorem c969trrl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrl.values = true := by
  decide +kernel
theorem c969trrr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trrr.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887303960363) c969trrl c969trrr (by decide +kernel) c969trrl_closed c969trrr_closed
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746223871682) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23223027037) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 11749501217
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333313ccc4fc31ff0c43331030c43c31000c330303c0c33c31
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c830cdcc3340032f0c34c0cd003c4030d30c37c0cd
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c303e0000c30033c3cbf0f20ccc8f332fcccbc03e
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c300fcc03cf00f0003cc00ffc00cf0c3fc30fc00f
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 14309501217
noncomputable def c971tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x72515000a000e4740002a0a28100003928a04000415051573520000602ad480001800000000060005380001806b8e00006000000003281
noncomputable def c971tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cdaaa0a835ab6aa82a0d5cd72a0a835ab5ca82a0d4adaaa0a8356d5a000ec94002aa0a835735c000e476ad7000391d6b9a000ec94ad72a0a835
noncomputable def c971tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908405021) c971tlll c971tllr
noncomputable def c971tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xada8076835736a01da0d4ad70076835735c01da0d6ad700768352b6b682a0d5cdada0a8352b5d682a0d5cd75a0a835ab5d682a0d6adada0a835
noncomputable def c971tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56c1505556b9b05415540568072ab96b9a01caae5b568072ab9015a3b42ae5ae68ed0ab9015b0542ae5ae6c150ab96d5b0542ae5b568ed0ab9
noncomputable def c971tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871655477) c971tlrl c971tlrr
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765503541) c971tll c971tlr
noncomputable def c971trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cd741506aa2b5c3b41aaaad7000038e000b0541aa8ad741506aa000a0000e38ad7000038e015a3b41555ae68ed05556d5a3b41555cd7000038e
noncomputable def c971trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cdada0a6c2ab6b6829b09cd75a0a6c2ab5d6829b08adada0a6c22b6aa829b09cdaaa0a6c2000a01c9aa9cd72a0a6c2ab5ca829b0aadaaa0a6c2
noncomputable def c971trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981874505386) c971trll c971trlr
noncomputable def c971trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b56800048f6b9b0541caeada80036ca735c000db69ae6800048fab6a01d9b08ada80036caab5c01d9b08ada80766c2736a01d9b09cda80036ca
noncomputable def c971trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5a000dd6dae68076743015a000dd2dae6800375b6b9aa829d0c056da0a7436b9a3b41cadb568ed072b015aa829d0dae6da0a743
noncomputable def c971trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025771) c971trrl c971trrr
noncomputable def c971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859456706) c971trl c971trr
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025301) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec01c87684150b414a8280018000), (unpackWindows 11 3 5 0x156d5cda95b5ab5ce6b8ad736ad6b9a02b40028000), c971t⟩
theorem c971tlll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlll.values = true := by
  decide +kernel
theorem c971tllr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tllr.values = true := by
  decide +kernel
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908405021) c971tlll c971tllr (by decide +kernel) c971tlll_closed c971tllr_closed
theorem c971tlrl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlrl.values = true := by
  decide +kernel
theorem c971tlrr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlrr.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871655477) c971tlrl c971tlrr (by decide +kernel) c971tlrl_closed c971tlrr_closed
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765503541) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971trll_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trll.values = true := by
  decide +kernel
theorem c971trlr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trlr.values = true := by
  decide +kernel
theorem c971trl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981874505386) c971trll c971trlr (by decide +kernel) c971trll_closed c971trlr_closed
theorem c971trrl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trrl.values = true := by
  decide +kernel
theorem c971trrr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trrr.values = true := by
  decide +kernel
theorem c971trr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025771) c971trrl c971trrr (by decide +kernel) c971trrl_closed c971trrr_closed
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859456706) c971trl c971trr (by decide +kernel) c971trl_closed c971trr_closed
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025301) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 15589501217
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc310f0c73c313f0c7f031000c330303c0c00c31
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc833323cccbc0320c33730cd300cbf032
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0c3fc30f3003fc3cbc03e0c0fbf003
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 16869501217
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c73c313f0c40c31000c330303c0c03c31
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc833323cccbc0320c33730cd300cbf032
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0c3fc30f3003fc3cbc03e0c0fbf003
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 18149501217
noncomputable def c974tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c73c313f0c40c31000c330303c0c03c31
noncomputable def c974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c30df0c3400f1cccc4f331fccc4030d
noncomputable def c974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c974tll c974tlr
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fcf0c3fc30f3003f00f8303efc00cf0f23cccbf332f00c830cdcc334c0320cccbf0f2
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c974t⟩
theorem c974tll_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tll.values = true := by
  decide +kernel
theorem c974tlr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tlr.values = true := by
  decide +kernel
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c974tll c974tlr (by decide +kernel) c974tll_closed c974tlr_closed
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 2) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 21989501217
noncomputable def c975tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cda8009835ab5c000e474ada80098352b5c000e4740000072515000a000e475cd7000391d00003928a0400000032810000a828a05ae380001800000000060005380001806bae00006000004150515
noncomputable def c975tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736aa82a0d6adaaa0a835ab5ca82a0d4ad72a0a835735ca82a0d4adaaa0a835ab6a982a0d4adaa60a835736a982a0d5cd7260a835000a982a0d4ad7260a835ab5c982a0d4002aa0a835
noncomputable def c975tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871209013) c975tlll c975tllr
noncomputable def c975tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15b0542ae5ae6c150ab9736a00660d6ad700198352b6a00660d6ada80198352b5c00660d5cdae60a835ab6b982a0d6ad7660a8352b5d982a0d5cd7660a8352b6b982a0d5cd70019835
noncomputable def c975tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15a0cc1555ae683305556b9b0541555b568130555015b0541555b56c150555015a04c1555ae68072ab96d5a01caae5b568330ab9015a0cc2ae5ae68330ab9015a01caae5ae68130555
noncomputable def c975tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714026681) c975tlrl c975tlrr
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778086453) c975tll c975tlr
noncomputable def c975trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x735c0cc1aa800280726aa735d0541aa8002c1506aa2b5d0541aa8ad703306aa2b5c04c1aa8ad7000038e735c0002e9aad7000395d2b5c000e575cd7000395d000a0000e39cd701306aa
noncomputable def c975trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab5d9829b08adae60a6c2ab6aa829b08adaaa0a6c2736aa829b09cd7660a6c2735ca829b09cdaa60a6c2ab6a9829b0aad7260a6c2ab5c0025b09cd7260a6c22b6a9829b0aad72a0a6c2
noncomputable def c975trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859010242) c975trll c975trlr
noncomputable def c975trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b9a04c1cadb56813072b6d5a000123eada80036ca735c0002f99ae68000ca72b6a000db29cda80196c2ab6a0065b0aad700196c2ab6b9829b09cd700196c22b6a0065b09cda80036ca
noncomputable def c975trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b9a000339db568000ce76b9a0065d0c056e60a7436b9b9829d0c056800374b015aa829d0c056a60a7436b9a9829d0db56833072b6d5b0541cadae6833072b6b9a0025d0dae6aa0a743
noncomputable def c975trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848649254699) c975trrl c975trrr
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982905493186) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878648882517) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x64039033082a004c33052a0a4c1400240018000), (unpackWindows 11 3 5 0x156d5cda95b5ab5ce6b8ad736ad6b9a02b40028000), c975t⟩
theorem c975tlll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlll.values = true := by
  decide +kernel
theorem c975tllr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tllr.values = true := by
  decide +kernel
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871209013) c975tlll c975tllr (by decide +kernel) c975tlll_closed c975tllr_closed
theorem c975tlrl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlrl.values = true := by
  decide +kernel
theorem c975tlrr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlrr.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714026681) c975tlrl c975tlrr (by decide +kernel) c975tlrl_closed c975tlrr_closed
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778086453) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trll.values = true := by
  decide +kernel
theorem c975trlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trlr.values = true := by
  decide +kernel
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859010242) c975trll c975trlr (by decide +kernel) c975trll_closed c975trlr_closed
theorem c975trrl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trrl.values = true := by
  decide +kernel
theorem c975trrr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trrr.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848649254699) c975trrl c975trrr (by decide +kernel) c975trrl_closed c975trrr_closed
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982905493186) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878648882517) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1573501217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dff0c400f1f03c40c31000c300303c0c0fc31
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00fcc0f8f0c3fc30ff3320c33730cd0ccc8303e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 2853501217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030df0c3700f1ff0c400f100c370c31f30c70031000c0f030030c4fc31
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c3f003cf003c000fc0033c30ff3320c0f83332cc3343032cccc80003
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 4133501217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30d00c37030d003c4fc31ff0c700f10f0c4cc31f30c40c31000c0f030c30c73c31
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3c30ff0c33000c0003c000c3003fcccb33323cccb00320c33730cd0ccc8303e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 7973501217
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c33320c0f8f0c3003c4030d000c0f030030c430cd
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 14373501217
noncomputable def c980tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b568003b25755a000ec94000007251500003928a040004150515000a000e475ce480001800000000ca06ad480001800000000060005380001806b9200006000002a0a281
noncomputable def c980tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aeada0a83573ab682a0d4adada0a83573aaa82a0d4002da0a835ab6b682a0d4adaaa0a835ab6aa82a0d5ce70003b25ab5c000ec95ae70003b25000aa82a0d5aeaaa0a835
noncomputable def c980tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744908405541) c980tlll c980tllr
noncomputable def c980tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b56da0aab9755b682aae5ce72a0aab9ab5ca82aae5ae72a0aab9015b682aae5b56aa0aab9755aa82aae5cea8076835ab6a01da0d5aea8076835015aa82aae4ad72a0aab9
noncomputable def c980tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15b0541555b56c150555ab5c01daae5ae70076ab9739c01daae5b568076ab9755a01daae5ce75a0aab9ab5d682aae5ae75a0aab9015a01daae4ad70076ab9
noncomputable def c980tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745002805945) c980tlrl c980tlrr
noncomputable def c980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745848399925) c980tll c980tlr
noncomputable def c980trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800038e000b0541aa9ae70ed05552b5c3b41556ad70ed0555739c3b415540568ed05556d5a3b41555ae741505552b5d0541556ad74150555739d0541555d568ed0555
noncomputable def c980trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cea80036da6d5a000123eada80036da000a01c9aa8ada80036da6baa000db6aada8ed06aa6baa3b41aa9ceac1506aaab6b0541aa9aeac1506aa2b6a3b41aa9cea8ed06aa
noncomputable def c980trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745916401322) c980trll c980trlr
noncomputable def c980trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d56aa0a7436b9ca829d0c056aa0a743ab5c3b41cadce70ed072b6d5aa829d0ead7415072b739d0541cadce7000048f2b5c000123dae7000048f2b5d0541cacad70ed072b
noncomputable def c980trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab5c000dd6dce7000375b6b9c01d9d0dce70076743015a000dd2dce75a0a7436d5a01d9d0dd56da0a743015b6829d0db56da0a7436b9d6829d0dd568076743
noncomputable def c980trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986198021955) c980trrl c980trrr
noncomputable def c980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016084493455) c980trl c980trr
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016152978773) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec01c87684150b414a8280018000), (unpackWindows 13 3 5 0x39d56bab56d4adab9ce6b9d56b8ad73aad6d5a02b40028000), c980t⟩
theorem c980tlll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlll.values = true := by
  decide +kernel
theorem c980tllr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tllr.values = true := by
  decide +kernel
theorem c980tll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744908405541) c980tlll c980tllr (by decide +kernel) c980tlll_closed c980tllr_closed
theorem c980tlrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrl.values = true := by
  decide +kernel
theorem c980tlrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrr.values = true := by
  decide +kernel
theorem c980tlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745002805945) c980tlrl c980tlrr (by decide +kernel) c980tlrl_closed c980tlrr_closed
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745848399925) c980tll c980tlr (by decide +kernel) c980tll_closed c980tlr_closed
theorem c980trll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trll.values = true := by
  decide +kernel
theorem c980trlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trlr.values = true := by
  decide +kernel
theorem c980trl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745916401322) c980trll c980trlr (by decide +kernel) c980trll_closed c980trlr_closed
theorem c980trrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrl.values = true := by
  decide +kernel
theorem c980trrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrr.values = true := by
  decide +kernel
theorem c980trr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986198021955) c980trrl c980trrr (by decide +kernel) c980trrl_closed c980trrr_closed
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016084493455) c980trl c980trr (by decide +kernel) c980trl_closed c980trr_closed
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016152978773) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 15653501217
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030df0c3700f1ff0c400f100c370c31f30c73031000c0f030030c4fc31
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c3f00fff003c000fc0033c30ff3320c0f83332cc334f032cccc80003
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 16933501217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30d0c334030d003c700f1c0c37cc313f0c40c31000c0f030c30c7fc31
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc30fc03ff000cf0033c30c303e0000f3332cc0c83332fcccb0003
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 20773501217
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0cf3400f100c340f0d3cfc0fff0000c0f0303c3c00c31
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03ff03ffc3ff3c30cf3c30ccc83f320c0f8ffc3
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 22053501217
noncomputable def c984tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2aa0a8352b6aa82a0d40000072515000105414540004950515000a000e47400000032810000a828a05b5b8000180000000006000538000180756e00006000000e4a281
noncomputable def c984tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce70009ab9015aa82aae5d568009ab9015a0026ae5b568009ab96b9c0026ae6ada8e4a8356baa392a0d40028e4a8356baaa82a0d5ceaaa0a8352b6a392a0d5cea8e4a835
noncomputable def c984tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944915253301) c984tlll c984tllr
noncomputable def c984tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce70e4aab9015b0541556ad70e4aab9755a392aae4ad70e4aab96b9c392aae5ce72a0aab9015a392aae6ad72a0aab9755aa82aae4ad72a0aab96b9ca82aae5b568e4aab9
noncomputable def c984tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce74950555015a01c9556ad74950555755b2541554ad749505556b9d2541555ce74150555015b2541556ad74150555755b0541554ad741505556b9d0541555b56c950555
noncomputable def c984tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714025301) c984tlrl c984tlrr
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878689622713) c984tll c984tlr
noncomputable def c984trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ada8000ba673aa0002e98002800038e6baa000e575cea800395d2b6a0002e99ce700725552b6a000e576ad70072555755a01c9554ad700725556b9c01c9556ada800395d
noncomputable def c984trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ada80726aa6baa01c9aa800280726aa6bab2541aa9ceac9506aa2b6a01c9aa8002c9506aa2b6b2541aa9aeac1506aa2b6b0541aaaadac1506aa73ab0541aaaadac9506aa
noncomputable def c984trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739575466) c984trll c984trlr
noncomputable def c984trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ce7007272b015aa829d0cad7007272bab5d2541cadce7495072bab5c01c9caead7415072b739d0541cadce7000048f2b5c000123ead7000048f2b5d0541cacad7495072b
noncomputable def c984trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ae7000374b739c000dd2db56800374b739c3929d0c056800374b755a000dd2db568e4a743755a3929d0dce72a0a743755aa829d0dae72a0a743015a3929d0dae70e4a743
noncomputable def c984trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878689621827) c984trrl c984trrr
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1987093931690) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878646007125) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ca4a841501c94a8280018000), (unpackWindows 13 3 5 0x39d56bab56d4adab9ce6b9d56b8ad73aad6d5a02b40028000), c984t⟩
theorem c984tlll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlll.values = true := by
  decide +kernel
theorem c984tllr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tllr.values = true := by
  decide +kernel
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944915253301) c984tlll c984tllr (by decide +kernel) c984tlll_closed c984tllr_closed
theorem c984tlrl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlrl.values = true := by
  decide +kernel
theorem c984tlrr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlrr.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714025301) c984tlrl c984tlrr (by decide +kernel) c984tlrl_closed c984tlrr_closed
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878689622713) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trll.values = true := by
  decide +kernel
theorem c984trlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trlr.values = true := by
  decide +kernel
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739575466) c984trll c984trlr (by decide +kernel) c984trll_closed c984trlr_closed
theorem c984trrl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trrl.values = true := by
  decide +kernel
theorem c984trrr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trrr.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878689621827) c984trrl c984trrr (by decide +kernel) c984trrl_closed c984trrr_closed
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1987093931690) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878646007125) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 421501237
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03300c3033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c4c3100c7031f0c73ccf3303cc033330c3c33f0cc333fcc
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f37f0dcc34f0d3337c0dc034c0dffc43f1cfc4ff1003430d
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fc0fcc3fffbcfe3ffbc03fcfbc3e3cfbf32f0c8f3230f8cfe
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 421501257
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1303c4fc310f0c73c31ff0c4f30cfcc30330c000c0f030ccc300c31
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30ff0c3fccc8303ecc0fb30cd0cccbc30d00c34c30d0c334f332
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 421501337
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4c0c3c30031f3c3ff000c3c30fcc000c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 421501357
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f0c00c40f1f3c3ff000c3c30fcc0c0c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 421501437
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e3f34c323cc8f3e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 421501457
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca04000290a2812c6b253a2d2b1aa14e8b4000b253a2d2b1ac94e8b4000a853a2d0b1a806e8b4ac6a01ba2d23538000180000000006000538000180000a01ba2d0b1aa14e8b4
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23588e4aab9000aa429116358a90aab98d62000eae4058a90aab90162392aae4b1a800391dac6a000e4740000072515000085214540004948515000a000e4740588003ab9
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14983809) c990tll c990tlr
noncomputable def c990trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac6a0000e38002a1486aa000a0000e3805880725558d6201c9554b1a800038e01632521554058a1485558d628521554b1a8e4a445ac6aa4291140028e4a445ac6a3929116358c948555
noncomputable def c990trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56800374b8d5a000dd2c0568e4a723015aa429c8e356a90a7238d5a3929c8c00280726aa2c6a01c9aa8b1ac9486aaac6a8521aa8002c9486aaac6b2521aaab1a80726aa
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763062683306) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763070817349) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c8725290a929085200018000), (unpackWindows 6 3 5 0x2b1a96358d6202c40028000), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14983809) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trl.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990trr.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763062683306) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763070817349) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 421501497
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e3f34c323cc8f3e
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 421501537
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3fc0fcc33ff8f3e33fbc033cc8fcd30c830d03c43f13334c3e
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 421501577
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc80fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 485501217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340f10034c0df3c3ff000c3c30fcc0031
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 549501217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3e30c8f3230fbc03
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 3173501217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30df0c37c0f1003c4c0f100c373c313f0c40c31000c0f0300f0c7fc31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ffc30c330fccc3c303ecc0f8f332cc3343332fccc8f0c3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 4453501217
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c43c31cf0c4fc31c30c4cc31000c0f030030c7cc31
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300320c33730cd000c8c30dc03c4030dc0c37c30d
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c303e0c00f3003fccc8c0f20cccb33323cccbc0f2
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f0cc3f330f3cc3fc00f0003f000f3003f300f
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258243) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258243) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 14693501217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033cc8c3e3cfbf03
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
