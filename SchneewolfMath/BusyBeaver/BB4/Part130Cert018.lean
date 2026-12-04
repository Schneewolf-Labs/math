import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1977M : Machine 4 := unpackMachine4 17507899217
noncomputable def c1977tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c3b86d9b41f0ed9b66d001b786d9b4006dd9b66d000000000600cf4800018084d2000060170ed9b66d0
noncomputable def c1977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e000ec9400061b6a1900003b62864000000320101b63b61b4170e8ed86d07c3a3b61b4000059b6a19
noncomputable def c1977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134298552016) c1977tlll c1977tllr
noncomputable def c1977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19f86da905705e1b6a417c1786da905f05d9b6a417c26000ec940030076c3d5c1766da904067d9b6a41
noncomputable def c1977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33e0db36dd40035b0db6d82e0db36dd4cf80076c4d7c163b629040678ed8a4182e001db13400336cdb6d
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582039927361) c1977tlrl c1977tlrr
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1583098116901) c1977tll c1977tlr
noncomputable def c1977trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e0db53ab9709800048e7c2600012380005b1430233e16c36dd400000643020000db50c08067800048e
noncomputable def c1977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c176c36169f05b6cd85a019edb361680035b14dbe82e16c53ab8cf85b14eae000cdb536f9705b6cd85a
noncomputable def c1977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891263209134) c1977trll c1977trlr
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x33e0000e76c0030ed87d382e0000e76c00359b67d382e03b616dccf80ed85b7000d86d9f4e0b861b65b782e166d96dccf859b65b7019e01da188067db0d85a5c1601da189f058076862000c000de4ccf861b65b7
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131875649626) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248510856053) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1db186dacdb0076b61adb340018000), (unpackWindows 9 3 5 0x3e135c2667c20b800cf7c16b82c0030000), c1977t⟩
theorem c1977tlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlll.values = true := by
  decide +kernel
theorem c1977tllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllr.values = true := by
  decide +kernel
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134298552016) c1977tlll c1977tllr (by decide +kernel) c1977tlll_closed c1977tllr_closed
theorem c1977tlrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrl.values = true := by
  decide +kernel
theorem c1977tlrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrr.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582039927361) c1977tlrl c1977tlrr (by decide +kernel) c1977tlrl_closed c1977tlrr_closed
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1583098116901) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trll.values = true := by
  decide +kernel
theorem c1977trlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlr.values = true := by
  decide +kernel
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891263209134) c1977trll c1977trlr (by decide +kernel) c1977trll_closed c1977trlr_closed
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131875649626) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248510856053) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 18787899217
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a2000f0b400069f8b1900003c6ac6406e8f1a7d800000000600d158000180955600006000000003201
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfc58c0a4d4800030200000190c08003634fc75000c01e35140688f1ab49346401e35552648000302
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416590208045) c1978tll c1978tlr
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c9a01e2bac0030f1a8db3464000eb8cd190f1a6bf6d640001a3c0030003893000da7e236da93000048301a201e25a8c930000483936a000e588068800058e8caa00016380036356ec601a38d3e58ab268000483
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104162050) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x78d69f800f18d3c0018000), (unpackWindows 13 3 5 0x4655936adac8d1900d1ac9b19364d4a4c96a4c64980030000), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416590208045) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104162050) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 21347899217
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x69b8b19019f8d2eb0006e8f1a6d80000000c804067ad6bac000000000600cf4800018084d20000600067e96bac0
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3634dc75000c01e34f40678f1ab4133e001e35340032d75d3d00003c6ac640678003c257c26000f0940036975d3d
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48999193) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67e97586a000d8d5baf8067e34d862019eb5d61a8067800048e0000dc58c08000575630200018d58c09f09800048e
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf800039e3000da6e1f6c0032eba7db000c3c69f6ccf8696b5d7000c000de4ccf80f1a5b733e0b5ad75ccf8634b5d7
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783563370) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1e34baeb4dc0078d2eab5d71a6e34bd2d6b5ac0018000), (unpackWindows 5 3 5 0x3e1333e0033c0030000), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48999193) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783563370) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 22627899217
noncomputable def c1980tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x186da86406d8ed86d00000000c8040002db6a1901b6b5adb4006de16b6d000000000600cf4800018084d2000060006ddb0b6d0
noncomputable def c1980tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd85b6db40678ed8a4133e001db1340032d6db6d019eb5ae904067e16ba41019e000ec95f098003b25000c01db0f4067db0ba41
noncomputable def c1980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15567385) c1980tll c1980tlr
noncomputable def c1980trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19f85b61680036174dbe000d6c536f8067ad6d85a019e0001239f09800048e00000190c0800036d430200016c50c080032d74dbe
noncomputable def c1980trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33e0000e76c0032db67d3000d86d9f4c0030ed87d333e185ad6dccf85b0b5b7019e01da188003000379333e0b5ad6dccf80ed85b7
noncomputable def c1980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27878545498) c1980trl c1980trr
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900782957) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db186d96db0076b61b85b56b6db0bc2d6b5ac0018000), (unpackWindows 5 3 5 0x3e1333e0033c0030000), c1980t⟩
theorem c1980tll_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tll.values = true := by
  decide +kernel
theorem c1980tlr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tlr.values = true := by
  decide +kernel
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15567385) c1980tll c1980tlr (by decide +kernel) c1980tll_closed c1980tlr_closed
theorem c1980trl_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980trl.values = true := by
  decide +kernel
theorem c1980trr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980trr.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27878545498) c1980trl c1980trr (by decide +kernel) c1980trl_closed c1980trr_closed
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 2) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900782957) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 23907899217
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3714302000d8d371d40000064302019e3c6a905f098003c25000c01e34f4cf80078d4d00003c6a86400000032010001a6e2866134800018000000000600cf4800018001ba3c69b400678003c25
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x33e0000e78ccfb0f1afff000da6e1f4ccfb0f1afaf33e03c696dc0030f1a7d3019e01e21a8067e35fb5a019f8d361880036354ebe019e0001239f09800048e019f8d2ed080030003793
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104153858) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x78d69b800f18d340018000), (unpackWindows 5 3 5 0x3e1333e0033c0030000), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 2) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104153858) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 25187899217
noncomputable def c1982tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x305c0031c2500016a418190c2c0031c250000710181952d5fc47f3000000030801000251a18190c766325ae00c7471e5a805ec624c7ac852d40032a3800000000600162400006002e2400006005ec418e4e7852d4ac47f30
noncomputable def c1982tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x268a24c650582a419588d582a623f88d526bc7276cc50c4d3b694bd0c4deb694bd26be63d6cc54504ac498a5001992d48750c4e63270890c4c71e40610019b4a344d266018e3c5d0018f2d48754505fc498a5
noncomputable def c1982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6468542509) c1982tll c1982tlr
noncomputable def c1982trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x26be632631e82a418e6b0e26bc71e631e450472754da0c4cf2d74920c4d92d7492450663d54da00199383a4e0c4c18e30420018f203a4e0c2c000120e000080c0c020000d0c0c02000120c0c02305c000120e0c4db4a446a
noncomputable def c1982trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x2689eb6832b82aa24c92f726893b6832b0c4cf475eeb26e871e8eb726ea6328eb70c4d9475eeb450474352ab26600032e3b82a818e869f001a51a2633001800316130018710263300196a42633450664952ab
noncomputable def c1982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8978130823974) c1982trl c1982trr
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 25431042) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 2 7 0x8931b4a7f10ac488fe63d7ad93b698c992d3cb47275a9071e94681951c4018e000c000), (unpackWindows 10 2 7 0x45049af82a49a22660c170c4c30b0018000), c1982t⟩
theorem c1982tll_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tll.values = true := by
  decide +kernel
theorem c1982tlr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tlr.values = true := by
  decide +kernel
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6468542509) c1982tll c1982tlr (by decide +kernel) c1982tll_closed c1982tlr_closed
theorem c1982trl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982trl.values = true := by
  decide +kernel
theorem c1982trr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982trr.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8978130823974) c1982trl c1982trr (by decide +kernel) c1982trl_closed c1982trr_closed
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 25431042) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 867907237
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c133073ccc333ccc0f33fcc
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3023c0bf023f37fcdf3343cdcf34302
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcccfeccf8f3efcf8ffe
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 867907257
noncomputable def c1984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03070c1c034ccd
noncomputable def c1984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1984tll c1984tlr
noncomputable def c1984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333efc08c3e0cfb302300bc020c08f02
noncomputable def c1984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033fcf8cfe3ff80f3
noncomputable def c1984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1984trl c1984trr
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tll_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tll.values = true := by
  decide +kernel
theorem c1984tlr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tlr.values = true := by
  decide +kernel
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1984tll c1984tlr (by decide +kernel) c1984tll_closed c1984tlr_closed
theorem c1984trl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984trl.values = true := by
  decide +kernel
theorem c1984trr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984trr.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1984trl c1984trr (by decide +kernel) c1984trl_closed c1984trr_closed
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 867907277
noncomputable def c1985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdff300c1c304ccd
noncomputable def c1985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1985tll c1985tlr
noncomputable def c1985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03e30f833ecc08f02c008c020c0bf02
noncomputable def c1985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ff8033c3f8cfecffb033
noncomputable def c1985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1985trl c1985trr
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1985t⟩
theorem c1985tll_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tll.values = true := by
  decide +kernel
theorem c1985tlr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tlr.values = true := by
  decide +kernel
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1985tll c1985tlr (by decide +kernel) c1985tll_closed c1985tlr_closed
theorem c1985trl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985trl.values = true := by
  decide +kernel
theorem c1985trr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985trr.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1985trl c1985trr (by decide +kernel) c1985trl_closed c1985trr_closed
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 867907297
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc080f02f0f3403cd30f3730020c334f00c0030430f0000c0f030cc3c330cd
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f3003ccc033f00cc03f30c3f8c33ef0cf8303ecfc08ff0200cfb30fe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 867907337
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333c0c0030c0c3c33cf03fc3f3000c3c3033c3ff0
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff830230f83cd0304ccd3f3433e
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 867907357
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300c1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f8fcd0c08ccd3c340cd0f34c3e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 867907377
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f330f833e0f34fcd0c08f3e
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 867907437
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc0304ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcff3e33f8ffe30f833e3f37fcd0c08f3e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 867907457
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337c01f3f3ffc0304ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccfe3cfbf3e3ff8c3ef0fbfcd0f34fcd0c0833e
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 867907477
noncomputable def c1992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc3c3cf3f3cf000c3c3033c0ff0
noncomputable def c1992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023f37fcd30083cdc304ccdf3373cd
noncomputable def c1992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1992tll c1992tlr
noncomputable def c1992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cf8c3ecc08f02fc0bc3e
noncomputable def c1992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033f3f8ffefff80f3
noncomputable def c1992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1992trl c1992trr
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1992t⟩
theorem c1992tll_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tll.values = true := by
  decide +kernel
theorem c1992tlr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tlr.values = true := by
  decide +kernel
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1992tll c1992tlr (by decide +kernel) c1992tll_closed c1992tlr_closed
theorem c1992trl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992trl.values = true := by
  decide +kernel
theorem c1992trr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992trr.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1992trl c1992trr (by decide +kernel) c1992trl_closed c1992trr_closed
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 867907497
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc08030203c0b300230f37c3cdfc00b30cd0030430cdcc3c000303c0c030f03c0f003cd
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f300fccc3f3fc0ccc033f00cc00f30c3f8c33ef0cf8303e3fc0bff0200cfb30fe
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 867907537
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30c08c3e0f04ccd0f3433e
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 867907557
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3f3ffc0304ff000c3c3033c3c3c
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cc33e3f3430230f8cfe
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 867907577
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcfff0ff000c3c3033c3c3c
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cc33e0f3430230f8cfe
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 3427915217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e03ccccd00c3c300304302
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 4707915217
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33020008c020c0b0c100c3c300304ccd
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc3cc00f0c3f0330308c3e00cc0f3
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5987915217
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e03ccccd00c3c300304302
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 8547915217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30430cd3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3f3e003cc0cf30c0f83c3e0cf343fcd00c08333e
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 9827915217
noncomputable def c2001tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x644000368b4019d0da78f58000000003100400000da7961900074c30c3d60001d78c30f580000000000c00644b000003008152c00000c00001d69e30f58
noncomputable def c2001tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x69e5860200019a78f69d401910da796810000000c41808000030c3da7500024c30c5924000978c3164900065a78c5924000078c3da75
noncomputable def c2001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 307953450146349) c2001tll c2001tlr
noncomputable def c2001trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x30f6890300025e30f49a8001969e3d26a0064400da81e8000078c59d664605400002c38000030c59d2600019a7967518000930c3d26a
noncomputable def c2001trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x64600000d56b0001800da791c646000369e5700018369e456c025269e30c3f00001e3da646c025230c30c3f00949e30c30fc06520da78c3f
noncomputable def c2001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25769857299) c2001trl c2001trr
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1722281888526) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0xda7800da69e3de30f30c3da78c78c30c30c0000c0000), (unpackWindows 7 3 6 0x6460000651815006440009000180000), c2001t⟩
theorem c2001tll_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tll.values = true := by
  decide +kernel
theorem c2001tlr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tlr.values = true := by
  decide +kernel
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 307953450146349) c2001tll c2001tlr (by decide +kernel) c2001tll_closed c2001tlr_closed
theorem c2001trl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001trl.values = true := by
  decide +kernel
theorem c2001trr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001trr.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25769857299) c2001trl c2001trr (by decide +kernel) c2001trl_closed c2001trr_closed
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1722281888526) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 11107915217
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00b3002030083c020c33730cd000c0f030003043002
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c00f33003c030f300cc03330c30b30c20c0f8c333
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 12387915217
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ecc0f833023cc0bf3020c33730cd000c0f030003040302
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3fc0f300c3cc30fff0cc00f30f0cf3c333f0ccc0f3
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 16227915217
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc08f0c20c334c0cdf033403cd0c307300100304f030000c330300c3c3300d
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc0ff300fc0f33003cfc03f3cccc033e0cccfc03e0cf08c03e0c0fbf333
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 17507915217
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08c020c0b0c100c3c300304ccd
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfc0f33308c3ec0cf0f3
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 18787915217
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cc0f333cc33f30fbccd0c080c100c3c303337c3e
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 22627915217
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3ffc000c103304fcf0000c0f0303c3c0f3f0
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f003cc0cf300cfc333e0ff3403020c0f83f3e
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 23907915217
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03308303e003cc30cd000c0f030003040302
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 25187915217
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400c10c334f3f0000c0f0303c3c0fff0
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0cf300cfc3f3e00c08303e0ccf800f3
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 867931237
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdf304cfdc307ccc0304cc1f033cf0c033c3000c303033c0ccc
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33cf833eccfbf3efc0b3023c0bffdcff4ffd0c08c3e
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 867931257
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c304cfdf3f700100c3c30f0300c1
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 867931277
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233f7cfdc0080c100c3c30f0330c1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3ecc08f02fc08033
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 867931297
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230f8c0233f7cfd0304030f0c3c0cc304302
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 867931337
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfd0c08c3e3033c0c00c3c3000300c1
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 867931357
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333f430230f80c100c3c30f030c3d
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 867931377
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c3c30f030cfd
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 867931437
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f430230f80c100c3c30f0f0cfd
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 867931457
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03cfcfd0c08c3ef0040c100c3c30f0f0cfd
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 867931477
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cfdf3f40c100c3c30f0f30c1
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 867931497
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f7cfd30080c100c3c30f0f30c1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ecc08f02fc0b033
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 867931537
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccc3e0f04cfd0c08cfe
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 867931557
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c3c30f0f0cfd
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 867931577
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c08c3e33f80c100c3c30f0f0cfd
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 867939217
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03cfcfd0c08c3e0307c3d00c3c30f004cfd
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 867947217
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c08c3ef0f8cfd00c3c300307cfd
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 3427955217
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f7cfd30080c100c3c30c0070c1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0f3c3ccc3ecc08f02fc0b033
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 4707955217
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302f3f7002300b0c100c3c300304cfd
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0f3c3cc0333c0bf0230fb033
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 5987955217
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0f3c3ccc3e3c0bf02c0cc302f3f4c02c304030f0c00c133f7302
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 9827955217
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008cfdf3f4c02c304c3d00c3c300307c3d
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cc0f3c3ccc3ecc08f02fc0b033
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 11107955217
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e03cccfd00c3c300304302
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 12387955217
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c08c02f008302c304cfd00c3c300307cfd
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f0f3003f00f30cfc3330f8033c0cc0f3
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 14947955217
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0c08c3e03cccfd00c3c300307cfd
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 16227955217
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0fc30230fbc3e0304cfd00c3c30f007cfd
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 17507955217
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcfd300b0c100c3c300304cfd
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc0f3c3ccc3ecc08f02fc0b033
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 18787955217
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302f3f4c02f00b0c100c3c300304cfd
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc0f3c3cf0333c0bf0230fbc33
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 22627955217
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3e03cccfd00c3c300304302
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 867971237
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfd0c08c3e03303cc00c3c3000300c1
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 867971257
noncomputable def c2038tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccffc3c0cf3303f0cfc0cf000c3c30f3c0ff0
noncomputable def c2038tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4fc1ff0703dc3043c1ff3300103073c1
noncomputable def c2038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2038tll c2038tlr
noncomputable def c2038trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bc020c0b3023ff7ffdf3f43fdcff4c02
noncomputable def c2038trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3fcf8cfe0cfb33e3cf8ffe
noncomputable def c2038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2038trl c2038trr
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2038t⟩
theorem c2038tll_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tll.values = true := by
  decide +kernel
theorem c2038tlr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tlr.values = true := by
  decide +kernel
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2038tll c2038tlr (by decide +kernel) c2038tll_closed c2038tlr_closed
theorem c2038trl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038trl.values = true := by
  decide +kernel
theorem c2038trr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038trr.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2038trl c2038trr (by decide +kernel) c2038trl_closed c2038trr_closed
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 867971277
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203070c133f43cc00c3c3030333cc
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccc3e0c0b3023c080fe
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 867971337
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ccc3033c0c3c33cf0ffc033000c3c30fcc000c
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe3ff4302ff300c133f4c3e
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 867971377
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3303ccff33ff000c3c30f3c3c0c
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccf3e3ff430230f8cfe
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 867971437
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f80f3f3f40c133f43023ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 867971457
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c3c300ff0cfd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 867971477
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03070c10ff33fc00c3c30f0f0ffc
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cccfef3fb0333c0bf02f008302cc08c3e
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 867971537
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccc3e0f04cfd0c08cfe
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 867971557
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03ccc3e3ff430233f83c1fff00c1f3f0030f0c3c3c0ff0cfd
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 867979237
noncomputable def c2047tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0333ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c2047tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1ff300c1f3303cccf330c1
noncomputable def c2047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2047tll c2047tlr
noncomputable def c2047trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bffd0c0b3020ff73fdff04cfdf3f4ffd
noncomputable def c2047trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fcf8cfe0cfb33e3cf8ffe
noncomputable def c2047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2047trl c2047trr
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tll_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tll.values = true := by
  decide +kernel
theorem c2047tlr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tlr.values = true := by
  decide +kernel
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2047tll c2047tlr (by decide +kernel) c2047tll_closed c2047tlr_closed
theorem c2047trl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047trl.values = true := by
  decide +kernel
theorem c2047trr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047trr.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2047trl c2047trr (by decide +kernel) c2047trl_closed c2047trr_closed
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 867979257
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30010307c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f703dc3f4cfdcf04fc13307cc10f07fc1
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2048tll c2048tlr
noncomputable def c2048trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3023c0bf02300bc02cff4ffdfff4302
noncomputable def c2048trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f333f8ffeccf8f3efcfb033
noncomputable def c2048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2048trl c2048trr
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048trl_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048trl.values = true := by
  decide +kernel
theorem c2048trr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048trr.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2048trl c2048trr (by decide +kernel) c2048trl_closed c2048trr_closed
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 867979277
noncomputable def c2049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3033c0c3333cf03fc3c3000c0c3033c3ff0
noncomputable def c2049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcf04fc103070c10f07fc1
noncomputable def c2049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2049tll c2049tlr
noncomputable def c2049trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33efc0b03e30f8302cc0b0023ff7ffd3008f02
noncomputable def c2049trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3cff8ffefcfb0fe33f8033
noncomputable def c2049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2049trl c2049trr
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049tll_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tll.values = true := by
  decide +kernel
theorem c2049tlr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tlr.values = true := by
  decide +kernel
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2049tll c2049tlr (by decide +kernel) c2049tll_closed c2049tlr_closed
theorem c2049trl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049trl.values = true := by
  decide +kernel
theorem c2049trr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049trr.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2049trl c2049trr (by decide +kernel) c2049trl_closed c2049trr_closed
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 867979337
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe3ff43020f04cfd0ff4c3e
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 867979357
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe3ff430203f4cfd0ff4c3e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 867979377
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f333fcc0307ff000c3c30f3c3c0c
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03ccc3e0ff4ffd0c08f3e
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 867979437
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c133f7cfc00c3c30f0f3ffc
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccc3e3ff7ffd0c08cfe
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 867979457
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c10f07c3df3f3ffc00c3c30f0f3c01
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30c08c3e0ff4ffdfff7c3e
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 867979477
noncomputable def c2055tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c3cf3f3ffcf3c0ff000c3c3033c3ff0
noncomputable def c2055tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdff04cfd0f073c13f07cfd
noncomputable def c2055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2055tll c2055tlr
noncomputable def c2055trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbc3e0cfb33e3c0bf02f008302cc08c3e
noncomputable def c2055trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcfffe33fbcfe3ffb033
noncomputable def c2055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2055trl c2055trr
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055tll_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tll.values = true := by
  decide +kernel
theorem c2055tlr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tlr.values = true := by
  decide +kernel
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2055tll c2055tlr (by decide +kernel) c2055tll_closed c2055tlr_closed
theorem c2055trl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055trl.values = true := by
  decide +kernel
theorem c2055trr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055trr.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2055trl c2055trr (by decide +kernel) c2055trl_closed c2055trr_closed
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 867979537
noncomputable def c2056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03cc3020f04cfd0ff4c3e
noncomputable def c2056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2056tl c2056tr
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056tl_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tl.values = true := by
  decide +kernel
theorem c2056tr_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056tr.values = true := by
  decide +kernel
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2056tl c2056tr (by decide +kernel) c2056tl_closed c2056tr_closed
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 867979557
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03ccc3e3ff430233f8cfd03043c1f3f0030f0c3c3cfff03fd
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 867979577
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f330f83fd0c08cfe0f07ffc0307c3c00c3c30f3f0cfd
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 867987237
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cff80f330fb3023c083fe33f40c1c30700c00c3c303330302
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 867987337
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf330f0cf03030cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f333f83fe3ff830230f8cfdff300c13ff4f3e
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 867987437
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80f30ff830230f8ffe33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 867987457
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30ff8ffefff8cfe0c08c3ef0fbcfe
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 867987477
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80f30ff8c3ef0f8ffef3f40c133f4cfc00c3c30f3f0302
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 867987537
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffe03ccc3e0f04cfd0c08cfe
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 867987577
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c08c3e0ff80c100c3c3033f0cfd
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 5987995217
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023008302cc0b0c100c3c300304cfd
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3f0f300cf03303cc00f
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 8547995217
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0cf300f3c3f3e00c08303e003cc30fd003040cc13cfc000303c0c00f303ffc03ffd
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 2) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 12387995217
noncomputable def c2068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0b3002fc00830fd000c0f0300030730fd
noncomputable def c2068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0ccc033f00cff3c2fc30833c23cf08303e
noncomputable def c2068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c2068tll c2068tlr
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3c03cf30f3cc0cf003cfc00ff033cff330fccf3f33fcccc3333cccccf33303ccfff33
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2068t⟩
theorem c2068tll_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tll.values = true := by
  decide +kernel
theorem c2068tlr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tlr.values = true := by
  decide +kernel
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c2068tll c2068tlr (by decide +kernel) c2068tll_closed c2068tlr_closed
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 16227995217
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e03cccfd00c3c300304302
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 18787995217
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc08cfdf3f40c100c3c30c304c02
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffc3cfc3fc0cfc3303cccff
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 23907995217
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03f08303e003cc30fd000c0f030003040302
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 2) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 871043217
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f30304030f004302
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 874243217
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccc3e3c0bf02c0cfc020c0b0c100c00c1300b302
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 877443217
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0cff0230fbc33cc0bc020c0b0c100c00c13008f02
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 883843237
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e033003000300c1
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 883851257
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e0304030033000d
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 883859257
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c30400d000800100c00ccc3300c1
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 883867257
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc3ecc08f0200ccc020034002030403003330ccc304302
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 883875257
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f330fb3023c08033300b0c100370cc00c00cc0304302
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 883891257
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e0304030033000d
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 883899257
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203070c1003400100c00ccc333001
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c3e
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 883907257
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00800d00080c100c00ccc3330c1
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 883915257
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f330fb3023c08033300b0c100370cc00c00cc0304302
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 883931257
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c3040cc00c0c3030330cc
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cf302c3f4c020c08f02
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 883939257
noncomputable def c2085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf004f01cf33ccc0f30c01c333cf003330f000c00f033c0ccc
noncomputable def c2085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf703dff0403d30f43c1cf04cc103070c1f304fc1
noncomputable def c2085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c2085tll c2085tlr
noncomputable def c2085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf02fc083023ff7ffdcc0bcfd0ff40fd3cf7f3d33f73fd
noncomputable def c2085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f333f8ffec3cf33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c2085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2085trl c2085trr
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085tll_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tll.values = true := by
  decide +kernel
theorem c2085tlr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tlr.values = true := by
  decide +kernel
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c2085tll c2085tlr (by decide +kernel) c2085tll_closed c2085tlr_closed
theorem c2085trl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085trl.values = true := by
  decide +kernel
theorem c2085trr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085trr.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2085trl c2085trr (by decide +kernel) c2085trl_closed c2085trr_closed
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 883947257
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033300b0c100f70cc00c00cc0304302
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 883955257
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00803d30080c100c00ccc3330c1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc3303ccc3ecc08f02fc0b033
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 883971257
noncomputable def c2088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03ccc3e0ff430233f803d03043c1033003003c03f00f300fd
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2088t⟩
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  decide +kernel
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 883979257
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e0304030033003d
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 883995257
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e0304030033003d
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 883843277
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03cccfe30f80fe0ff830203043c1033003003c03f00f3003e
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 2163843297
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80f303040300330302
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 3443843297
noncomputable def c2093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c304002c00800100c00ccc3300c1
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f3c3cc033cc08f0230fb033
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2093t⟩
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tl.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 4723843297
noncomputable def c2094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f3c3cc0333c08c3ec0cc3020008c02030403003330ccc307302
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2094t⟩
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  decide +kernel
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 8563843297
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80f303040300330302
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 9843843297
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203070c1000800100c00ccc333001
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cc0f3c3ccc3e0c0b3023c08033
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 21363843297
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0f333f8ffe0fcc30203043c1033003003c03f00f30c3e
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 22643843297
noncomputable def c2098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f80f303040300330302
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2098t⟩
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  decide +kernel
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 883843337
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80c100c03300330302
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 3443843357
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc020300b0c020c00b00c13000b300230c040301c0c0700cc000c000ccc000400c1
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f003cf00f3c0cccc03300cccc3330c0f830c2cc30b0302cf008030230c0b0033
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 4723843357
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c02c3008cc02cc00b00020c0080c0200307030130c0700cc000c000cc00c0700c1
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03ccc00f30ccc0333c0ccc00f3000cf30c20c0f8c30200c0b03020c308c033
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 6003843357
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330083c02030083002cc00b0c0200307030130c0700cc000c000cc00c0700c1
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03ccc00f30ccc0333c0ccc00f3c00cf30c20c0f8c30200c0b03020c308c033
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 9843843357
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30203c0803c103c0400c103008300100c0400cc000c000f000f303301
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0f3033c03f303ccc00f33003c3c3e0c3f8303e0cf08003e030f80333
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 2 3 2 0xc0), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 11123843357
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc00f300cc30c20c0f80333030083002cc0080301000c000cc003040302
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
