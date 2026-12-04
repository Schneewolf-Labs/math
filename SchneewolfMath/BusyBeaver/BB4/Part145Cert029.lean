import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2493M : Machine 4 := unpackMachine4 10296396477
noncomputable def c2493tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x85735541869d05207000005016a15c00032150d3df4184d5400001554186931a8574184c85434f7c0003550215cd00001a2c14f7c00035501a1c5000003000000000000c0081c500000300000140000203053df4184d540
noncomputable def c2493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xd6a14184d05d0053c00d07d84d6a16135574135a8400d55d0456a16135574115a8506134175a8570002cd216a15d061d348452070000d015000000003140400004184c50135a1c0003405456a100355741
noncomputable def c2493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 235875308930305) c2493tll c2493tlr
noncomputable def c2493trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8572154187538015a0d5421620001434183c8a15c800000b0e0000154184c59a857550613360052000001c08014f6135507d5cd3d84d541f4014f0035507d0053d84d07d85734f61341f615cd3c00d541f5735a00000702
noncomputable def c2493trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15a613418875cd6984d0621c00054d54183f00014355060fe15cd0d54183f85735355060fe15cd4d060f6a0052000d0607e15cd0d060f6a0056935508589735a4d5421620001534183da9735a0034181f
noncomputable def c2493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408305584578914) c2493trl c2493trr
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408258119737185) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x5506184d50035506134d54035506134000d00000c0000), (unpackWindows 13 3 6 0xd6a115a85735a00569a8575cd3c014f85734014835a1c5207000140000), c2493t⟩
theorem c2493tll_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tll.values = true := by
  decide +kernel
theorem c2493tlr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tlr.values = true := by
  decide +kernel
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 235875308930305) c2493tll c2493tlr (by decide +kernel) c2493tll_closed c2493tlr_closed
theorem c2493trl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493trl.values = true := by
  decide +kernel
theorem c2493trr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493trr.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408305584578914) c2493trl c2493trr (by decide +kernel) c2493trl_closed c2493trr_closed
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408258119737185) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 10299596477
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32ff37ccd3f34032fc37c0d3c34ff1c3c4cf13034ccd
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfef0fb33ec0fbff200f8c3ecfcbcf20fcb0f2ccc80f233c8ff2
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ff03f30f003cffefff83fe33fbcfecffb00f
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 11585996477
noncomputable def c2495tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00c0cc33c3300c030f00c3c0c00330000c0c030f00c0c330
noncomputable def c2495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c7f0f1033c43cf10c3c730f1fcc333031003c4f0f1
noncomputable def c2495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c2495tll c2495tlr
noncomputable def c2495trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330033c00cc0f2f03c83003cc334c032ff3c7300d0c337c032
noncomputable def c2495trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3fc00f00c3cc30f3f00ffc030300c3c03cf00cc00f
noncomputable def c2495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2495trl c2495trr
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2495t⟩
theorem c2495tll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tll.values = true := by
  decide +kernel
theorem c2495tlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlr.values = true := by
  decide +kernel
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c2495tll c2495tlr (by decide +kernel) c2495tll_closed c2495tlr_closed
theorem c2495trl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trl.values = true := by
  decide +kernel
theorem c2495trr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trr.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2495trl c2495trr (by decide +kernel) c2495trl_closed c2495trr_closed
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 11713996477
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd300c830f1cc3c430cd3c0333031000c0f0300c03000f1
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3cfc0300c3cc30f0300c3c0300cc8c332f0ccb3c03
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 11905996477
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x656e01c62e115b80038b8656e000e2e115b80718b8000a0001030002ba4a40c0000000060107280001800000e9286000003a4a614
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2a38baf24a8380037152a2a01baf240ca806ebc92a0e0000a040000003281656e38c62e115bc6318b8656f18c62e00004943281
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192807831736) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150374aaa8a8ac63175d032b18c5d740540000382032a01c5d74a8a8e3175d2a2b18baf240cac62ebc92a2a01c5d740ca8e3175d
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1918ba55c0540e2e957001838ba55c054462e957000a374948c002c5d25230151174aaa800645d2aaa015001ba47c00045d2533
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625107114) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54373051337) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x117486e946311c6201c63170e2e00dce9280018000), (unpackWindows 7 3 5 0x654a8a800c0150541c0028000), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192807831736) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625107114) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54373051337) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 12289996477
noncomputable def c2498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9dbb339b8027639ce6e009dce739b8027799ce6e0add80039b8000000006014728000180000a000143009d80739b8
noncomputable def c2498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48e6edd92a8e000dc54004cdd6dc1015a01bb744aa38000281027639bb36009dce6ecd8027799bb3600000003281
noncomputable def c2498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42360215992) c2498tll c2498tlr
noncomputable def c2498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382001399cddb4004bb3376d00133765db40048e7376d001399bb764004bb2edd9015a01cddb4004ce7376d
noncomputable def c2498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28e6eb37000199bac9c0003b2eb27000a3751aac055006ea1f0001375920c00065d64830001375a05c0004e6eb27
noncomputable def c2498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61670531) c2498trl c2498trr
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290202585) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26eccdd6766799ce7398e7300e6ecbb3374e6e1cdc01b80018000), (unpackWindows 6 3 5 0x5680aa0012551c0028000), c2498t⟩
theorem c2498tll_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tll.values = true := by
  decide +kernel
theorem c2498tlr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tlr.values = true := by
  decide +kernel
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42360215992) c2498tll c2498tlr (by decide +kernel) c2498tll_closed c2498tlr_closed
theorem c2498trl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trl.values = true := by
  decide +kernel
theorem c2498trr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498trr.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61670531) c2498trl c2498trr (by decide +kernel) c2498trl_closed c2498trr_closed
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290202585) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 12353996477
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd300c8f0f1fc3c430cdfc0333031000c0f0300c03000f1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ff0c3cfc33ff0cc030f030cc3c330ccc8f332fcccb3c33
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 12609996477
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16935c5400035c92812a8e000dc540003a4d715000b26ba890aa38000281000000006014728000180000a00014300000003281
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb2b49b4c0028dd26ab0168e95a51c05a5a56947016969362e800049ae4832d232b4acd405500003820168e9362e8055006e91f
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775390309173) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d2b3a5695a4374a4d7006eb49ae9340018000), (unpackWindows 5 3 5 0xb40154551c0028000), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775390309173) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 14273996477
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd03370f130370cd30c4ff03033c3000c0c3033c00f1
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0cf03c0fc3f2cfc80f23f37032c3c8303
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 14337996477
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cd30f3730cdc03c430cd00f34300ccc0c430f0000c0f030cc3c000f1
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03ff033f30f0c033f30cff3f0300f0ccf0303c0f0f030fc0f03c3
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 14913996477
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccdc3c7c0df334c31ffc0c0cf3c0030f0c0cf03fc00f1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0fff3330fc33fcccfff20ccfcf2c0c8cf23fc8f33
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 14977996477
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f34c03200f3430cdcc334c3cdcc0c4300cfc03030f0000c0f030cc3c000f1
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcc33ffcfcc033ff0cffff330cfcf3f3303ccc3f333fcccf3f3
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 15169996477
noncomputable def c2505tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03330f00f3c33cf0cccc33f30000c330303c0c030f0
noncomputable def c2505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdccc373f0d303340cf10fc333031003c7300d
noncomputable def c2505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c2505tll c2505tlr
noncomputable def c2505trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2300c8c0f2333c803cd03334cccdcf334c3cd
noncomputable def c2505trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f300fccc3f00cfc3f330cccf333303ccf3f33
noncomputable def c2505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c2505trl c2505trr
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2505t⟩
theorem c2505tll_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tll.values = true := by
  decide +kernel
theorem c2505tlr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tlr.values = true := by
  decide +kernel
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c2505tll c2505tlr (by decide +kernel) c2505tll_closed c2505tlr_closed
theorem c2505trl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trl.values = true := by
  decide +kernel
theorem c2505trr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trr.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c2505trl c2505trr (by decide +kernel) c2505trl_closed c2505trr_closed
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 15297996477
noncomputable def c2506tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc33cf0ccfc330f0000c0f0300c3c03cf0
noncomputable def c2506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3730cdcf33400f10fc333f0ccc0c430cd
noncomputable def c2506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2506tll c2506tlr
noncomputable def c2506trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccccff203cccc032ccf34cfcdcff34c3f2
noncomputable def c2506trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fccf3f033fc033f033cc03f303fccc33f
noncomputable def c2506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c2506trl c2506trr
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2506t⟩
theorem c2506tll_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tll.values = true := by
  decide +kernel
theorem c2506tlr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tlr.values = true := by
  decide +kernel
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2506tll c2506tlr (by decide +kernel) c2506tll_closed c2506tlr_closed
theorem c2506trl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506trl.values = true := by
  decide +kernel
theorem c2506trr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506trr.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c2506trl c2506trr (by decide +kernel) c2506trl_closed c2506trr_closed
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 15361996477
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff0323337ccd0cfccf103c70f1f030030f0c0c0c30c7cf1
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 16641996477
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030300f1
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ff0c8cf2f3cbc3f
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 17985996477
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff0323334032330cc3103c700c00c3c3030330f1
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 18049996477
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c700d303303100c0c30f0c0c31
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3c0ccc30cfc3033337032300f303
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 18305996477
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c730c30c40f1c030c0c00c3c30003030c
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f03c8c033334032c0c8cc3
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 18625996477
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcf3c0c8cf30cfcccd03c70f1f030030f0c0c0c30c7ccd
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 18689996477
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1f034ccd30c7c3100c3c3030300f1
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 19009996477
noncomputable def c2514tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300dcc0c400f1033c4330c000c0f0300c0303f0c
noncomputable def c2514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd333373ccd00f3730cdcfc34c0cd0c3340ccd
noncomputable def c2514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c2514tll c2514tlr
noncomputable def c2514trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330cccf333303ccf3033303c8ccf230fc80333
noncomputable def c2514trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfccc3f00cff3cf30c3cf30f30f3ccc03f
noncomputable def c2514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c2514trl c2514trr
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2514t⟩
theorem c2514tll_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tll.values = true := by
  decide +kernel
theorem c2514tlr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tlr.values = true := by
  decide +kernel
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c2514tll c2514tlr (by decide +kernel) c2514tll_closed c2514tlr_closed
theorem c2514trl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514trl.values = true := by
  decide +kernel
theorem c2514trr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514trr.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c2514trl c2514trr (by decide +kernel) c2514trl_closed c2514trr_closed
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 20929996477
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35c8281000a3745aa0aa380002810000000ca04002c5ae9a0000000006014728000180000a0001430002ba6e9a0
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401ba27c00045ae4030000e9b900c0004dd37152a8e000dc540003a2d7150000d74dc540550000382
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81560193) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4dd36ba63745d3745ae00dce8b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81560193) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 21057996477
noncomputable def c2516t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116b900c055006e89f0000e42100c05500003820000842100c00035c84032a8e000dc54aa380002810000000ca04002800050c000000006014728000180000a3745aa00003a2d715
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdd18b5c01b9d16b5c8721084200018000), (unpackWindows 4 3 5 0x154551c0028000), c2516t⟩
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  decide +kernel
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 21185996477
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04004b6318d0001318c6340aa38000281000a374daa0004ba6d8b8000000006014728000180000a0001430004cdb18d0
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55006e99f000136b920c0003634483000118d120c0004631a250000e9b5c540004db1a250000d8c68940550000382
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083978517) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ba718c5b18cdb100dce9b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083978517) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 21569996477
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000e054aa380002810000000ca040003e09281000b57c2c900028e157a8000000006014728000180000a0001430002d5957d8
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16d0ab2b3c00055f0483015401c2a7c05b32acacf01540000e0805b32af9c200010abe054b69d59563d2da638558f405b42af9c2
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53147669) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70ad595abe001c2157b2af8558cab00018000), (unpackWindows 5 3 5 0xb60154551c0028000), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53147669) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 21697996477
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116b920c055006e89f0000e4a520c0550000382000094a520c00035c94832a8e000dc54aa380002810000000ca04002800050c000000006014728000180000a3745aa00003a2d715
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdd18b5c01b9d16b5c9725294a40018000), (unpackWindows 4 3 5 0x154551c0028000), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 21761996477
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf13c3c7f0f10c3c73031003c730f13cc33f00c0cc30300c000c0f0303c033f30c
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33f00cfcc33f300fcc0f2f03cbc03f300c830cdcc337fcf1cf3c4fcf1cc037c032
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 23045196477
noncomputable def c2521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c33ff0f3c03f0fcc0030f0c033003c000c
noncomputable def c2521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c34c0df0373f133c43f13fc40f130c4f313f30cccf3303ccff330f1
noncomputable def c2521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2521tll c2521tlr
noncomputable def c2521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03b3f2003bcf2c3c8cf20fcb332c0c8332ff34ccdf334fcd00c80f2
noncomputable def c2521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33fcf3bcce0f3b0cecc380ce333803f
noncomputable def c2521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2521trl c2521trr
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2521t⟩
theorem c2521tll_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tll.values = true := by
  decide +kernel
theorem c2521tlr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tlr.values = true := by
  decide +kernel
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2521tll c2521tlr (by decide +kernel) c2521tll_closed c2521tlr_closed
theorem c2521trl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521trl.values = true := by
  decide +kernel
theorem c2521trr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521trr.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2521trl c2521trr (by decide +kernel) c2521trl_closed c2521trr_closed
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 23051596477
noncomputable def c2522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c2522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340323337ccd3f37c0d3c34ff1c3c4cf13037f0d
noncomputable def c2522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2522tll c2522tlr
noncomputable def c2522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e033b00ecfc800e0c38cf2f3c80f20ccb332c3c83f2
noncomputable def c2522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fc3ce333bccecf38c3f
noncomputable def c2522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2522trl c2522trr
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2522t⟩
theorem c2522tll_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tll.values = true := by
  decide +kernel
theorem c2522tlr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tlr.values = true := by
  decide +kernel
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2522tll c2522tlr (by decide +kernel) c2522tll_closed c2522tlr_closed
theorem c2522trl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522trl.values = true := by
  decide +kernel
theorem c2522trr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522trr.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2522trl c2522trr (by decide +kernel) c2522trl_closed c2522trr_closed
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 23054796477
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x263652974055806ca45000eca52914003d294a452a0e0000a040000003281000000006010728000180000a0001030a838003615
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32948cf00014a5227c0028d948af001c3652f1c00032979ba00014a44e080003291716000a3645688054006c89f
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x294a32941b2801b00018000), (unpackWindows 4 3 5 0x150541c0028000), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 23061196477
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55b294a452a26ca52914055806ca450001170ca04a8380036152a263652914002d22e40c2a0e0000a04000522e180000000006010728000180000a00010300000003281
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5432948cf01514a5233c0028d948af01514a466e8054006c89f000b4a522bc0028d915a2000b4a4568800032917162a274a52914054000038200014a45c5805432919ba
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23037823557) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x529465283652948b291a45c01b00018000), (unpackWindows 4 3 5 0x150541c0028000), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23037823557) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 23067596477
noncomputable def c2525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032ff34032f337f0d3334fcdf037ff13037cf1c3c4cf13fc4f0d
noncomputable def c2525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2525tll c2525tlr
noncomputable def c2525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30e303bc0e003bcf2cfcb00ec3cbf3203cb332f0c83323cc8cf2
noncomputable def c2525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33fcf38ccef3380ce3c3bf0ec33803f
noncomputable def c2525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2525trl c2525trr
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2525t⟩
theorem c2525tll_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tll.values = true := by
  decide +kernel
theorem c2525tlr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tlr.values = true := by
  decide +kernel
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2525tll c2525tlr (by decide +kernel) c2525tll_closed c2525tlr_closed
theorem c2525trl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525trl.values = true := by
  decide +kernel
theorem c2525trr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525trr.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2525trl c2525trr (by decide +kernel) c2525trl_closed c2525trr_closed
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 23077196477
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f6980038b1015601b3154a8380036158a0e0000a0400000032818a0e000d8540078d98b54b4de3662d50002800040c000000006010728000180b4e20001030a838000281
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3662abed388d98aaf9bec01b2788054006ca9f9c5001b2a7ed388d955a27da6cc55f18000331579601500000e0a7140000382000a36556880fb006c9e2
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685831400533) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b3001b00018000), (unpackWindows 12 3 5 0x9bec07d9f69da71b4de003e71400a88a0e541c0028000), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685831400533) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 23080396477
noncomputable def c2527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c0d3c37f0d33c4ff13cc40f1c3c4c0d
noncomputable def c2527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2527tll c2527tlr
noncomputable def c2527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e03fbcf2cfcb03e03cb0f2ff37032ccc8cf2
noncomputable def c2527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f00ff03f33fbcfecff8c3f
noncomputable def c2527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2527trl c2527trr
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2527t⟩
theorem c2527tll_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tll.values = true := by
  decide +kernel
theorem c2527tlr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tlr.values = true := by
  decide +kernel
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2527tll c2527tlr (by decide +kernel) c2527tll_closed c2527tlr_closed
theorem c2527trl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527trl.values = true := by
  decide +kernel
theorem c2527trr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527trr.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2527trl c2527trr (by decide +kernel) c2527trl_closed c2527trr_closed
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 23083596477
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32ff37032f337f0d3334fcdf037ff13037cf1c3c4cf13fc4f0d
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ef0fb33ec0f8ff2ffc8c3ef3cb0f233cbf32ccc8f3203cb3f2
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ffffb3fe3ff8cfe03fb0fef3f803f
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 23086796477
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x263652f7c0028d948af001e3652f1c00032979ce000a364568800032979be015001b227c05400003822a0e000d854055806ca452a0e0000a04000000018041ca0000600002800040c0000000ca040003291796
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b2801b00018000), (unpackWindows 4 3 5 0x150541c0028000), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 23099596477
noncomputable def c2530tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7ccc3c33f0cff33ff03033f3000c3c30f3c3c0c
noncomputable def c2530tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff370323337ccd3f37c0d3c34ff1c3c4cf13037f0d
noncomputable def c2530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2530tll c2530tlr
noncomputable def c2530trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe33fb33effcb03e03f83f2cfc8cf203cb0f2f3c8ff2
noncomputable def c2530trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fcffe0ffb3fefff8c3f
noncomputable def c2530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2530trl c2530trr
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2530t⟩
theorem c2530tll_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tll.values = true := by
  decide +kernel
theorem c2530tlr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tlr.values = true := by
  decide +kernel
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2530tll c2530tlr (by decide +kernel) c2530tll_closed c2530tlr_closed
theorem c2530trl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530trl.values = true := by
  decide +kernel
theorem c2530trr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530trr.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2530trl c2530trr (by decide +kernel) c2530trl_closed c2530trr_closed
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 24385996477
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc830cdcc33700f1cc0c400f10c034c30c00c33030cc003000303c0c0000c0c0303031
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f00cff033f000fc3cc3cf30f003fc330cc0c30330c00c3003cb00f2c030cccc3
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 24705996477
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a0e0000a040003a2a614000148a9850002800040c000000006010728000180000148a8600002d22a40c
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a274a52914a89ba94a450326ea52914a898dd4a450001150ca04a838003715032601ba9140c98dd4a45
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2532tll c2532tlr
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x194a5233c0063a948cf01514a5233c0060dd48cf0000ea454cc00052915330150ea5233c0028dd152300194a466a8054006e89f0018ea466a80540000382001837466a80543a919aa01514a466a8002d291523
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54176336453) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x294a3a941ba94a45d488dd100dd48a80018000), (unpackWindows 5 3 5 0xc0150541c0028000), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54176336453) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 25025996477
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c032cc334c032cc0373031003c430cd3cc33f00c0cc30300c000c0f0303c033f30c
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33f00cfcc33f300fcfcf3ff3cfc03f0f3cff0f3033cf30f3f03c830f33c3cf3cf3
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 25089996477
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d6d6b5500136b5ad54004bad5b45015a01bad34004dab6b552a8e0000a040000003281000000006014728000180000a0001430aa38003715
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa375aadc00056d6aa700016b5aa9c0028dd36ab0000eb5625c055006e99f00016ac520c00056d548300016b5520c0005ab6aa7
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb5ad5b5ad5b0dd675aa01b80018000), (unpackWindows 4 3 5 0x154551c0028000), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 25409996477
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x169b5c5400035c92812a8e000dc540003a6d715000b36ba890aa38000281000000006014728000180000a00014300000003281
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb3b4db4c0028dd36ab0168e9da71c05a5a769c7016969b62e80004dae4832d233b4ecd405500003820168e9b62e8055006e99f
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775390313269) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d3b3a769da6374e6d7006eb4dae9b40018000), (unpackWindows 5 3 5 0xb40154551c0028000), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775390313269) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 7742828477
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0c30c7c310c3330c00c3c303030f0c
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0f2f0f8ccfc0cbc3230f4cfdf3f40f2
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 9022828477
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf70f1f0f433d30c7c3100c3c3030300f1
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf2f0f8ccfc0cbc32fcf4cfdf3f4cf2
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 10293236477
noncomputable def c2538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf00c0303cf0033c0ccf0cf3c030f0cc3c000f0000c0f030303c0f0f0
noncomputable def c2538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc733f1cc0c400f100fc4cccc0f330f0cc3033030cc03330fccc
noncomputable def c2538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c2538tll c2538tlr
noncomputable def c2538trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fb303ec00f8c03ef00fb33fd300c8c3fdcc3f403fd0cff4003e
noncomputable def c2538trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33cfccfcc33cf0cf0f33f333e3c03fc33ec0cf8c33e0ccf830cf
noncomputable def c2538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c2538trl c2538trr
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c2538t⟩
theorem c2538tll_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tll.values = true := by
  decide +kernel
theorem c2538tlr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tlr.values = true := by
  decide +kernel
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c2538tll c2538tlr (by decide +kernel) c2538tll_closed c2538tlr_closed
theorem c2538trl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trl.values = true := by
  decide +kernel
theorem c2538trr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trr.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c2538trl c2538trr (by decide +kernel) c2538trl_closed c2538trr_closed
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 10299636477
noncomputable def c2539tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ab13bd52a0e000de54003e275bc5015a054ef54a838000281000000006010728000180000a00010300000003281
noncomputable def c2539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18c4ea780540153a9e00013c4ea780006275382000f8c4ef54054000038200013ac4e080006275896
noncomputable def c2539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022442453) c2539tll c2539tlr
noncomputable def c2539trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41de000143c003cf189de000f8c62778003e2789de000aac4ead8a83800a9be015a0562778003ab189de
noncomputable def c2539trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ef8c4f15c07bab13c5701ef3c4f15c07bcf18c4f01ee056313c07be278c4f01eeac6313c07be318c4f
noncomputable def c2539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746116394063) c2539trl c2539trr
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715609762) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc6313c6158c627802b189d7189cf135626054c0050000), (unpackWindows 6 3 5 0x5680a82a0e001c0028000), c2539t⟩
theorem c2539tll_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tll.values = true := by
  decide +kernel
theorem c2539tlr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tlr.values = true := by
  decide +kernel
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022442453) c2539tll c2539tlr (by decide +kernel) c2539tll_closed c2539tlr_closed
theorem c2539trl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539trl.values = true := by
  decide +kernel
theorem c2539trr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539trr.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746116394063) c2539trl c2539trr (by decide +kernel) c2539trl_closed c2539trr_closed
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715609762) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 10302836477
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd0c3c4f0f1fc3c7f00ccc0c4300c000c0f0303c03000f1
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfcc0f8f00f0033cf332fccc83332f00c80332cccc8303e
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 20533236477
noncomputable def c2541tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2541tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4fccf3303cccf33fcc
noncomputable def c2541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2541tll c2541tlr
noncomputable def c2541trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd3fc7ff133f43fd
noncomputable def c2541trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fff3fe03fb0fe0ffbc3f
noncomputable def c2541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2541trl c2541trr
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2541t⟩
theorem c2541tll_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tll.values = true := by
  decide +kernel
theorem c2541tlr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tlr.values = true := by
  decide +kernel
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2541tll c2541tlr (by decide +kernel) c2541tll_closed c2541tlr_closed
theorem c2541trl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541trl.values = true := by
  decide +kernel
theorem c2541trr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541trr.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2541trl c2541trr (by decide +kernel) c2541trl_closed c2541trr_closed
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 23067636477
noncomputable def c2542tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1f325caf4007c8172bd001f2b5caf4007cae4bbc801f325aef20adcc96bbc82b72b92ef2007cad6bbc801f205aef20adc816bbc801f2002ef20000000018041ca0000600002800040c2b72002ef20adcad6bbc8
noncomputable def c2542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x56c9777e5015ab5ddf94003c9777e5015a05ddf94056c972cd1000e05ddf94003ad777e5015ab5cb3440568172cd1000eb5cb344003ae54cc10000000ca04a838003795000e05cb344003c972cd1
noncomputable def c2542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722494030465) c2542tll c2542tlr
noncomputable def c2542trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3c96b93e000eb5ae4f8056ad6b93e000e05ae4f8002ad72a362a0e002e4f8056816b93e000125ca8780540172a1e0000b5ca8780002e5438201500000e080004a903820000b952058002ae546a2
noncomputable def c2542trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77c9725df01de05c977c077ad725df01deb92d77c077c96b5df2b5f25ad77cad7ae4b5df01deb5ad77c077816b5df2b5e05ad77c077800b5df000eb92e4f9077800058f2b5e002d77cad7ad6b5df
noncomputable def c2542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23296653630) c2542trl c2542trr
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988116965) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x172a49725ae405c9725c96b5ad605ac0058000), (unpackWindows 6 3 5 0x5680a82a0e001c0028000), c2542t⟩
theorem c2542tll_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tll.values = true := by
  decide +kernel
theorem c2542tlr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tlr.values = true := by
  decide +kernel
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722494030465) c2542tll c2542tlr (by decide +kernel) c2542tll_closed c2542tlr_closed
theorem c2542trl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542trl.values = true := by
  decide +kernel
theorem c2542trr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542trr.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23296653630) c2542trl c2542trr (by decide +kernel) c2542trl_closed c2542trr_closed
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988116965) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 23093236477
noncomputable def c2543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1ff30c310f333cc3f300f1
noncomputable def c2543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2543tll c2543tlr
noncomputable def c2543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fb032c0f80fecff4ffd33f7cfd0ff7ffd
noncomputable def c2543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffef3f83fecffbc3f
noncomputable def c2543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2543trl c2543trr
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2543t⟩
theorem c2543tll_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tll.values = true := by
  decide +kernel
theorem c2543tlr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tlr.values = true := by
  decide +kernel
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2543tll c2543tlr (by decide +kernel) c2543tll_closed c2543tlr_closed
theorem c2543trl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543trl.values = true := by
  decide +kernel
theorem c2543trr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543trr.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2543trl c2543trr (by decide +kernel) c2543trl_closed c2543trr_closed
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 23096436477
noncomputable def c2544tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31f330fccff33c0c00c3c303030ccc
noncomputable def c2544tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4ff1ffc43f1c3c4cf1f3c73f1
noncomputable def c2544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2544tll c2544tlr
noncomputable def c2544trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfec0fb0fe33fbffd0ff73fd3ff7032
noncomputable def c2544trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3fcff8ffefff8cff
noncomputable def c2544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2544trl c2544trr
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2544t⟩
theorem c2544tll_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tll.values = true := by
  decide +kernel
theorem c2544tlr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tlr.values = true := by
  decide +kernel
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2544tll c2544tlr (by decide +kernel) c2544tll_closed c2544tlr_closed
theorem c2544trl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544trl.values = true := by
  decide +kernel
theorem c2544trr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544trr.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2544trl c2544trr (by decide +kernel) c2544trl_closed c2544trr_closed
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 23099636477
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f2f3f4ffdfff40f1c3c4c0c00c3c3030c4cfd
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3ff3f83fe3fcbff233fb3fe
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 24450036477
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff40fdc3f4cfd30c40f100c3c3030330f1
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30ffc3f0f0f3c33f0c0ff
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
