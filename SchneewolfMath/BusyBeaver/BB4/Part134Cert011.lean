import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c864M : Machine 4 := unpackMachine4 14977579337
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03043c1f330f0cfc33fcc3033ff00033f3000c3c30f3c3c0c
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffd0ff4ffd0c08f33
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 14977579357
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d03043c1f0f7cccf033f0cf3c0030f0c3f30ffc3fcc
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33fff7cfd0ff4ffd0c08f33
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 14977579397
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd0f07fcc0304cfdfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3ff3ccf33fcccc330c08033f0cfff3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 14977579437
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 14977579457
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bce72953778003dadbbeb36ee390000000320100019ce4806efa8f798e4bbeadde6392efae7398e400000000602ef58000180bbebbce6392efa807b8e4
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ddfb9b77540048f79cdd4dde39b7755377b66ddd54ddf99b7756efaef336c5bbea3dcdb16efacdb36c5026f36ef2f6efa80736c5bbeb9ccdb16efab7736c5
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41742220477) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d63b9b67b400000643027d6239b67b5f58b66d9ed7d6399b67b5f58807b9e57d6336ee795f588f799e57d639ce6795f58ef399e57d62dde6795f5880039ed
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4dde3de6b9d377b779ae700139c92e6d377e739ae74ddfbce6b9c09be739793026fbce5e4d377800058f0000321920c0006486483026e000de4c0048064b9b
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108151554) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1266130141) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x9b7601edbbc8f79de739ce5bb98f73de679cce6d98073dcdb99b5b368e6dce4801900018000), (unpackWindows 5 3 5 0x137bbea9bbc0048000), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41742220477) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108151554) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1266130141) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 14977579497
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 14977579537
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330cfffd0ff4ffd0c08f33
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 14977579557
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcffc333ccc033fff430230cff33
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 14977579597
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd0f07ffc0304cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3ccf33fcccc330c08033f0cfff3
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14987187217
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30302fc3f4000200c0b00c1000c3f03000304f0fd
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf38f3cefcf3bc0cef0c0b000e3033833ce
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33330cfcc330f0cc0c330c0ccf033fc0cf0c33
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f3fc3ccf333ff0cc3333ccccff333
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 14999987217
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b57ee7b9e00000000c805b57de7b9e06d5e01ee781317de7b9e04c5fb9ee781317ef179e06d5fbc5e781317df179e0000000006022d580001806d5f7c5e781317807b9e0
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6430200017c10c0a2dacf73dbd8b6a3dcf6f4098cf73dbd00123de2f14098e2f3dbd8b6b8bcf6f53168003dad00018be2e940004f78ba502633de2ed40988f73dbd
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103776769) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1316800058f0262000da4c00060864834c5bb9ef1580000c8648300018b9920c004de7bc460013b9ef118098807bc360001bc5cc080006f17c260013bc5f119316de7bc56
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c5b7c5eb8d316ef17ae38b6a3de1f7c098cf787df8b6b3de1f7c098e2f87df8b6b8be1f7c004df1789b0012019226c004df0489b0013bc5e26c0988f787df
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41040184979) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99709698) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1b9eef3d807b9ef03de317c6f17be2f3dcc7b9e2f3be0801900018000), (unpackWindows 5 3 5 0x45b5026298b40048000), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103776769) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41040184979) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99709698) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 15015987217
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc0fc0c333cffbf3fe0cccff0fd00c0800c1000c3f0303c3f433fe
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 15019187217
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fefc0080302fc0f8f0fd000c3f03000307f0fd
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0f33c0fc0c330cff8f3fefcff83333
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 14977595337
noncomputable def c877tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cf000c3c30fcc3ff0
noncomputable def c877tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7fcc0307ccc3c33f0c3330fcc
noncomputable def c877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c877tll c877tlr
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3fff33f0ccf3300ccffdfff430230cfcf3
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877tll_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tll.values = true := by
  decide +kernel
theorem c877tlr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tlr.values = true := by
  decide +kernel
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c877tll c877tlr (by decide +kernel) c877tll_closed c877tlr_closed
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 14977595537
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3fffcfc3ff3fff33f0ccf3300ccffdfff430230cfcf3
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 16263843217
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08c02f00bcc103070c10008f010c0730130040300007001f007f01
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33fc38033f03bf020038c0e3c3bc33
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 16267043217
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038302cc0b0c20307cc100c3c01fc07002
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333c3bf0e00ccf33
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 16270243217
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c1c304f0100c0c01f007f01
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef03800ecc08f02fc0b00e
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc3300cf03330cc333
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cff03f33cfcf300fcc3f
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 16276643237
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10c080c1f007f01330400c303033000c3030ccc3c0c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f3ccff33f3cc03330ccf0ef03830efc3bc33
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 16276643257
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300bcc1000bf01cc04f010307c01c004c01f0300300030c0c0004301
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcc3ff0ffcf33ccff3300fcc33fc38033f0383020038c0e3c3bc33
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 16276643277
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302f304002c00bc01fc04c0c00c000cf0300c1
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038f0efc3bc33
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 16276643297
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00efc00400c100c08f00c000c0300ccc033f00c
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f030cc33333c3ccf033300cfc033cc0cff033
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 16276643337
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380c1f304302f033c0100c000c3033f01
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333c3bf0e00ccf33
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 16276643377
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30200380c1f304002f033c0100c000c3033f01
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038f0efc3bc33
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 16276643397
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe303bcc1fc040c10c08c01f004c0c00c000cf030f01
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ff3cc03f30ffc333ccc0333c3bf0e30cff33
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 16276643457
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0800efc040c1f304c01f004c3c00c003cf0f0f01
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc33f038f0efc3bc33
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16276643477
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f020c08f0230080c1f307c023c04c01f004c3c00c003cf0f3f01
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fff3f00fff33f3ccc3ff0cc03330ccf0e303bc0efc38f33
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16276643497
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380c1f304302f0f3c0100c003c30f3f01
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333c3bf0e00ccf33
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 16276643577
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e0c080c20307c01fc07cc13cf3c3c0cf003c00c033030f3f3c
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff3cfc3ffccc3333ccccf330cfcce00cc0ce3c3bf0e333bc33
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16279851217
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340020034cc1f304c0dfc04001f00433000c3030ccc00c1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff0e00cc30e303bc0e3c38c33
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 16283043217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383020038c0e0307cc100c3c01fc04002
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffccfcf3f0ffc33fc3803330ccf33
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 16286243217
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bcc10c0800e3c07f0100c0c01f0040c1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3ff0ccf33fc3803330cff33
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 16292667217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30200c0b03023c33700cdf0337f0cdc0307f001003073030000c03030fc0c000cd
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f3c3cff0f3ccccffc330cccff333f30cc0c33c30ccf03ec00fbc03efc0f8fc33
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 16292747217
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc0fc0c333c0fbf03e0ccccf0fdfc3f7f001000c3f030003040302
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 16295843217
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0c08c3ef0f80c100c3c01fc07cc1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 16299043217
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8302fc0bcc20307cc100c3c01fc07c02
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33fcf803330cff33
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 16302243217
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0c08c3ef0f80c100c3c01fc07cc1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcf3f0fcf3300ccc33f0cff33
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 16308643237
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x71a45144c4560025970000011a8400071a00044c4560000964045285c540002594514a17150001c6804513115825971a4514514520965c6800114514825971a0114514520000001131685c240000000000000c00965c6800000111025971a0000114520000964000485c54
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25f45144c58e4025970000044c6900025f00044c58e496552c04514523125954b45145148c400097c04513163925954b00001148c496552c0000004010000000000031004000070044c59a8400965c0114526a10025971145149a8400001c4513166a1096552c001145231
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10580600412215940) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x25945144c39c8000024044c5a17e00000044c44c39c802595514514a12e00025900044c39c8000964045130e7200965500045284b800000000031060200965500000484b8025970045144c6900001c45131131a4025970001144c6900965c45145131a402595404514a12e
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x24044c39f6700000945130e7d9c025954045130b4700000944c44c64ec025954001130b4700965545144c2d1c00002400031191b00025901131154cc025954000000b0f000000003106240c000000c44c38903000259000003544c000965144c45533
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2548069409150) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 7697735109737) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x45131601131645145201145200045245145101145100045145131101131100001145144c01144c44c44c00044c0000c4000004000003000000), (unpackWindows 6 4 6 0x965c00001c000259009655000009000000), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10580600412215940) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 3) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 3) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 3) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2548069409150) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 3) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 7697735109737) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 16308643337
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3300cc3333c013c33c0c0c3000c00c03303033f0c
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfff33f0ccf33f3cff3e00cfc3e0c08c3e3cf8c33
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 16308643377
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ce200136b80049376cce9bebb66d964000006430200016cd8c0a71580002010000000c804099ed9bb3c000000006000006ed9b240266026ed126fa809b659
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13379376ae74cdecddab9c004806499b00136cda66c099eed97db00019b1920d338800058f4cde4db3759337b36cdd60000321920c0998003893
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1261923534) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdb36026f76cb37626ed6cd99b6136c00c800100018000), (unpackWindows 5 3 5 0x1334ce299bc0048000), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1261923534) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 16308643477
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80c1f304302f3f3c0100c00fc33f3f01
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc333cfbf3e00ccf33
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 16308643497
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80c1f304302f3f3c0100c00fc33f3f01
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ff0ccf33fcf803330cff33
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 16318251217
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1bb35ad6c84eecd6b5b213bb000d6c806ec06b5b213bb01ad6c806ec06b5ae01bb35ad6b800000000602bbb000069006ec0035ae01bb000d6c8
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135d8004b75003606badd409d81ad9590036d6b656409db5ad9590272d6b5d2535d800d9590000000c80409c800d749027206b5d2400d81ad959
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960708862465) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35b2eee0012d6cbbb800481aeee60012d6bbb9809a81b2eee0276d6cadd40000064302003606cadd409d81b2b750036d6cadd53588004eae
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12d6cb3dc09a809ddc70012d97775c00481b2cf700120192a6c00035ddda70000d97520d358800058f026a000e24c000365dda7
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13132931) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3680168821) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd6c80d935ae035cd6b40d6800d00c800100018000), (unpackWindows 7 3 5 0x9aec09d801b026a9ac40048000), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960708862465) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13132931) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3680168821) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 17537443217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcf33ccff3330fcc33f3080330c080300307c02fc0bc33
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 21377443237
noncomputable def c908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f8e0e318b0be3918c62c137c462ce2cbe38000e2c2f8e00718b04df000038b137c006ce2c00000000602f8e00001800000c76f09137c0e2ce2c
noncomputable def c908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4df001c59c400c458ee6c0000000c80537c0003671026e362f13009bc58bc4c063838b2ae018e462cab8026e002f13000c0d8ee6c
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106837756600) c908tll c908tlr
noncomputable def c908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1563920c09bc62c7620000cab1d880000c8648300000190c0809b806c7624df118c59c400c0d95671003116559c409b8e2c762
noncomputable def c908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13163b77d3798e2c5d74de718b175c0048d8eddf026f16566cc004b2acbbb026e000e64c0048064b9b026e36566cd379806c5d7
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338284967311) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338970936945) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x22ca8d958c6238c4038c58e1b1ccab23160e2c00d801900018000), (unpackWindows 5 3 5 0x26f8003004dc0048000), c908t⟩
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tll.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlr.values = true := by
  decide +kernel
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106837756600) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trl.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trr.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338284967311) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338970936945) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 21377451257
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f8e00037c8be3801bdf2009b800bc44026e392f11009bbe4bc44063801caac018e0df2ab000000000602f8e00001800001266f09018e3df2ab0
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4df001be5c400c0e4ce6d0030f9339b537c00039714df001cb8b537c0df2e2dbe38f7bdf2000000032014df000038b537c3df2e2d
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3267947853768) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1593120c09bbdf266200012ac99880000c8648300000190c0809b80726624df0f7be5c400c0e559710030f9565c409b8df2662
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12f93377d3788df25d74de2f7c975c0048e4cddf026e395632c09bbe558cb026e000e24c0048064b9b00132acaecd37880725d7
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338016531855) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338970667377) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f2a8e559564f7c86f900727bde37bc037be4c1c9801900018000), (unpackWindows 5 3 5 0x26f8003004dc0048000), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3267947853768) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338016531855) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338970667377) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 21377459257
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc3333f000800c1f0037f0cc000c0f0ccc00040302
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 21377467257
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f0ccccf0f3fc0cf30333c0cc0c3300c0bc00dc000bf0cc000c0f0cc00307c033
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 21377475257
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033c0c0bc302c00cf00c1f0037f0cc000c0f0cc003040302
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc0ff3333fccccf0f33f0cffc33030cf0c33f30cc3333
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 21377491257
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c03300f00c30f0c0cc0f3000c0c30f0c3f30
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc373c1003700d03070c1f330fccff303c1
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf02fc08033f3373cd03370cd3334302
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcffffcc03f3ccff33f3ccc3f
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 21377507257
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c00f00333ccc
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b3cd000b30d003700d0c370cd
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c914tll c914tlr
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcc3fffcc03ff0fff33f0ccf3300cc3023c0bf0230cfcf3
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 21377531257
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd0cff403c13000400c1f00f7300c3c33000f0000c330303c3c0f3cc
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03ffc3fc003f3c3ccf3f3f00fc0c330cccc03020c00b300203c083f33
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 5 3 2 0xfcc3f00), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 21377571257
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f703dccf40c13f33fcc0f07cccffc0ccc0fc003033c3cf03fc03cc
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3fccfcf3f0ffc3300ccc33fff43fdcff4ffd0c08f33
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 21377587257
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304ccc00c00f00333ccc
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308302030b0fdc0f433dccf73fd
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc333f0bfc200cfc33
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 21380643277
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b8e00037d8ae3801bdf6009a800bc44026a3b2f11009abecbc44063801da6c018e0df69b000000000602b8e00001800001666f09018e3df69b0
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d7000038b800c0ed3b710030fb4edc400000643024d7001bedc535c0defb71ae38f7bdf6000000032014d70000edc535c3defb71
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2993069946840) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13b3120c00c0ecce6e0030fb339b80000c86483026a37d998809abdf66624d7037db8b935c3df6e2e026a01d99880005a76662
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26afb4e36c0048eccdd70012fb3375c09a8ed38db4d6201d973d3588df65cf026a000e24c0048064a9b001369daacd358bdf65cf
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329426597263) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330366606894) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b3df61bec01d9f698ed37bde37bc037becc1d9801900018000), (unpackWindows 5 3 5 0x26b8003004d40048000), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2993069946840) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329426597263) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330366606894) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 21383843277
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff03f030ccf033fc0cc333300c0800c1f000bf0cc000c0f0ccc0007c00e
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 21390243277
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ccf033f0c0bc00ec00cf00c100c0bf0cc000c0f0cc003070302
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc0ff3333fccccf0f33f0cffc33030cf0c33f30cc3333
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 21403043277
noncomputable def c921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c00f00333ccc
noncomputable def c921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bf0200383020008c02f008f02
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c921tll c921tlr
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcc3fffcc03ff0fff33f0ccf3300cf30ec33b3ce30cfcf3
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  decide +kernel
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 21415843277
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fc0c330ccccf0f3003040302000c0f0cccc007c03e
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21435043277
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304ccc00c00f00333ccc
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf803ec0f8fc20308cc2f30bfc2
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cccf33fcccc33c3fb3fe00cfc33
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f3fcfff3f0fcf3f
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 21377459297
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cdf033400c1c0307000d3c333f0cc000c0f0f0fc3c00001
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf030230c0bc3020000b0002ccf34f3cdfcf340302
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc330f0cc0c33c30cccc33cc0ccf033300cfc0330c0cff033
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcf0f3fc3cfc03fcccccf3333f0cffc330cccff333
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 21377475297
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc08fcdff343c1ff300c10f37cccffc0ccc0fc003033c3cf03fc0fcc
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ffcfff0fffcfc0fff3ffc3fffcf03ffcccc33f0ccf33f3cf33f
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 21377491297
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf300f0c3c33003cc3cfc00ff0000c0f0f000fc0fff0
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333300c080f02030cc33cd3ff3000c103f043fcd
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fff00fff03f003fc0ff33c3cc03f33cfccfff3
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03fffcfff0fffc33fffc3fc03fff0ffff3ff
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 21377499297
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30ff000c0cf0f3c3ff0
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c34f0dfc34c0d0c040c10037c0d
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0ccf33fccc033ff340020c08c33
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcffff3fc0ffc3fccff0ff
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 21377515297
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc00cc3333cf000c00f033c0ff0
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ff3430200cc3cdff300c10f04fcd
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fccf30cccf33fccfcf3
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcffff3f0cff33f3cff0ff
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 21377531297
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083fd3ff7ffd3333ccc00c0cf0f3c00c1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc0ffc3fccfff3330cfc333ccfcf3
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 21377555297
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc0cccf3303f000c0cf0f3c0ff0
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfffd0c083fdff300c10f04ffd
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03ff0ffcf3f0ccf33fccfff3
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
