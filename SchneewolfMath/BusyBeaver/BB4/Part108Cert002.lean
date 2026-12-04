import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c330M : Machine 4 := unpackMachine4 20865904897
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30ff000c0c3033c0c0c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f203f43fd03cb003
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 24705904897
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c33300c13cc0c0c00c0c300cc030c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0c3330f03fc00f30303f40f20fc80c3
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 533104897
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300c1fcc3cf000c3c300cc3ff0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33cc80f233f4ffd30c83ce
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 552304897
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3203c83fe030403d00c3c303030cfd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 555504897
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40c100c3c30303003d
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cffefffbcfe03cbc3e33f83fe
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4417904897
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03200f40fdc3f7ccc0304c0c00c0c3033330c1
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03fff2c00f3f2c3c83f23fc8c03
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 8257904897
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c03d00c0c0c03040f2
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 9537904897
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cb003300c0c100c0c0c000403d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 14657904897
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f7f0cc00304003d0c03030cc000c03030cc0c0f0cc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc3003000fcc03f3cfcbf3f2003c803f20cfc8c003
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 21057904897
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc03043c13fc0c0c00c00f033c0ccc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0030ff40f20fc8c03
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 22337904897
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c03d00c0c0c03040f2
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 23617904897
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c03d00c0c0c03040f2
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1985904897
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c0cf3f203cb0f20fc8ff2
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 3265904897
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00040c1c304ccc00c0c303033ccc
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f2c3f40f2c3cb3f2
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 4545904897
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f200c80f2c3cb3f2
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 5825904897
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8033c0cf3f203cb0f20fc8ff2
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 9665904897
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013333ccc00c0c303030001
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb033c3c83f203f70fd03cb3f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 14785904897
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff2c0cf3f203cb0f20fc8ff2
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 16065904897
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c13333ccc00c0c303030001
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb033c3c83f203f70fd03cb3f2
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 22465904897
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc304cc1f304cccf330c0c00c0c30f0300c1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff233cbcf2c3f40f2c3c83f2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 23745904897
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb033f3c83f203cb0f233cb3f2
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 25025904897
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03333cfcf3cfc8ff203cb0f20fcbff2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 872304897
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec0cf0f230c80f20ffb0c100f4c0c00c3c300304cfd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 875504897
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203070c100c3c30303003d
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfec3cbc3e33f83fe
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 2305904897
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccccf3030cc0c033300ccc33030f0cc3c000f0000c30030c03c3000c
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f400fd30f07c3c1000f7c0c100f0700c1fcf3000c13030703c1
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f2f03c803f2c0fc800f2c03c8c3fd00ff703fdf0ff4c0f2
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf000ccc0333003f3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 3585904897
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f403fdfcf3000c1000f7300c0cf3330f0000c030f00c030f3cc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cf3ffcbfff2300cc0ff20ffc8c0f2f0ff400f2f03cb3ff2
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 6145904897
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cc0cf3333cc3c33030cccc333f0cccc3c3c0f00c3c300f0000c000f0303c0300c
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f4c0fd000f4f3c1fcf0400fd0cf04c3c1f0f0403c10030700c1c0f0733c1
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff23cfcbf3f20cfc8c3f2f0fcb33f200fc800f2c03c8c3fd00ff703fdf0ff703f2
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3003cc033c003fc00f000ccfff2fffc83ff233fcbcff2cffcb0033
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 8705904897
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf433d3330fcc0304ff03030f3000c0c3033c0f0c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3330ff40f20fcb0f3
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 9985904897
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c100304c0c13cc043301ccc07f3013cf33300c0cf3330f0000c030f00c033f3cc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cf300ccc0cf3ffc83ff2cffcbfff2f03c800f2303c8c3fdc00f403fdf0ff40ff2
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 12545904897
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd0cf40fd0f04fcc030403d0330c0c3c30cf000c00f03fc0ccc
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30fc3cf3333ccf0330fc803330cf3f3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 15105904897
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d00ff4f3ccfcf3000c10c033300c000c030f0cc3c033cc
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fffff2300ccc0ff0ffcb3ff2f0ff400f203fc8fff2
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 18945904897
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc330c0ccf033030cc0c03000cc000c030f0cc3c300cc
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd000f403fdc0ff400c1ccf30f3ccfcf3300c1
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc83ff2cffc8fff2c3fc8cff2003cb00f203fcbcff2
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff300ff303f303fc003f0c0cf30333c0cf003f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 21505904897
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc83fd03cb0330304ccc3f30ff000c0cf0303003d
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 25345904897
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f4fcc03043c13030ccc00c0cf00fc03cc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f303c83f2c0ccff3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 8897904897
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf30cf40c100f4c0c00c03303c300f2
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 10177904897
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f04f010c073010304001c004ccc00c0c0c3f30c01
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f00fc0cccf3c33f0f20fc83fd00f40fd03cb3f2
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 15297904897
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f200f40fdc3f7ccc0304c0c00c0c3033330c1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffc0cccf3cfc8ff2ffcbcf3
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 21697904897
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4fcc03043c13fc0c0c00c0cf00fc0ccc
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0330ff40f20fc8cf3
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 206704977
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c300380f20fc830e03f40c100f4c0c00c0c303330032
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 238704977
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fd00f40fdc0cbccc0304c0c00c0c3033330c1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3e300f03e0cfbff2cfc8ff200fb33e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 16661104997
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0c0c3c33f3000c3c300cc3cf0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f38c320cf4cfd3ff4f32
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 16693104997
noncomputable def c371tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4e6b00003744dce6b0000030c0000d000007240000d00e397240000000e3918000000000001800026b000001809ce6b000001809ce6b0000030c
noncomputable def c371tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6e7300e39b4c9ce7300e39b4cdce7300e39b4c0027300e39b4c9ee6b00003744dee6b000037440001300e39b4c04e7300e39b4c
noncomputable def c371tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 121405840570180) c371tllll c371tlllr
noncomputable def c371tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdef7300e39b4c06f7300e39b4c9ef7300e39b4c9cf7300e39b4cdee7300e39b4c0037300e39b4c04f7300e39b4cdcf7300e39b4c
noncomputable def c371tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x32019ef6b00071a64def6b00071a64dcf6b00071a640036b00071a6404f6b00071a649cf6b00071a6406f6b00071a64
noncomputable def c371tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2658585221732) c371tllrl c371tllrr
noncomputable def c371tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2795452493962060) c371tlll c371tllr
noncomputable def c371tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9ce730000059adce73000038ad0000000009692000001c72969204e73000038ad000040000048d0000400e3948d00013000038ad9ce73000038ad
noncomputable def c371tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x27300071cce0001300e395ba0000000071cce9ee73000035ba00013000005ba04e73000035ba06e73000035badee73000035ba
noncomputable def c371tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3886168013800858) c371tlrll c371tlrlr
noncomputable def c371tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4f73000715d200273000715d200373000715d29ee7300071cce9ce7300071ccedce7300071cce06e7300071ccedee7300071cce
noncomputable def c371tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9ce7b00e395da0027b00e395da04e7b00e395dadef73000715d2dcf73000715d206f73000715d29ef73000715d20001b00e395da
noncomputable def c371tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2761367619048914) c371tlrrl c371tlrrr
noncomputable def c371tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86255828671694) c371tlrl c371tlrr
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 477245953) c371tll c371tlr
noncomputable def c371trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9ef7b00e395da9cf7b00e395dadcf7b00e395da06f7b00e395da0037b00e395da06e7b00e395da9ee7b00e395dadee7b00e395da04f7b00e395da
noncomputable def c371trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3730006e9afdee73000069af002730006e9af06e73000069af04e73000069af9ce73000069afdce73000069af9ee73000069af
noncomputable def c371trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3922486272169434) c371trlll c371trllr
noncomputable def c371trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x27b00e349af0001300e349af0001b00e349af9ef730006e9af9cf730006e9afdcf730006e9af06f730006e9afdef730006e9af
noncomputable def c371trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9cf7b00e349af0037b00e349af04f7b00e349af9ee7b00e349af9ce7b00e349afdce7b00e349af06e7b00e349afdee7b00e349af
noncomputable def c371trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86290202839471) c371trlrl c371trlrr
noncomputable def c371trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 87355340286383) c371trll c371trlr
noncomputable def c371trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x4e731c736dcf000001c736dcf000131c736dcf002731c736dcf000000000e9b706f7b00e349af9ef7b00e349afdef7b00e349af000001c72e9b7
noncomputable def c371trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdcf731c736dcf04f731c736dcf9cf731c736dcfdee731c736dcfdce731c736dcf06e731c736dcf9ee731c736dcf003731c736dcf
noncomputable def c371trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2760268584283599) c371trrll c371trrlr
noncomputable def c371trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6e7b1c736dcf9ce7b1c736dcfdce7b1c736dcf0027b1c736dcf9ef731c736dcfdef731c736dcf0001b1c736dcf04e7b1c736dcf
noncomputable def c371trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdef7b1c736dcf06f7b1c736dcf9ef7b1c736dcf9cf7b1c736dcfdee7b1c736dcf0037b1c736dcf04f7b1c736dcfdcf7b1c736dcf
noncomputable def c371trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2795487316110799) c371trrrl c371trrrr
noncomputable def c371trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 122540189248975) c371trrl c371trrr
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3887301900061103) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3886202388452826) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xe39000710000300000), (unpackWindows 31 4 5 0xdef7b9ef7b06f7bdcf7b9cf7b04f7b0037bdee7b9ee7b06e7bdce7b9ce7b04e7b0027b0001bdef739ef7306f73dcf739cf7304f7300373dee739ee7306e73dce739ce7304e73002730001300000), c371t⟩
theorem c371tllll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllll.values = true := by
  decide +kernel
theorem c371tlllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlllr.values = true := by
  decide +kernel
theorem c371tlll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 121405840570180) c371tllll c371tlllr (by decide +kernel) c371tllll_closed c371tlllr_closed
theorem c371tllrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllrl.values = true := by
  decide +kernel
theorem c371tllrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllrr.values = true := by
  decide +kernel
theorem c371tllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2658585221732) c371tllrl c371tllrr (by decide +kernel) c371tllrl_closed c371tllrr_closed
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2795452493962060) c371tlll c371tllr (by decide +kernel) c371tlll_closed c371tllr_closed
theorem c371tlrll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrll.values = true := by
  decide +kernel
theorem c371tlrlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrlr.values = true := by
  decide +kernel
theorem c371tlrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3886168013800858) c371tlrll c371tlrlr (by decide +kernel) c371tlrll_closed c371tlrlr_closed
theorem c371tlrrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrrl.values = true := by
  decide +kernel
theorem c371tlrrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrrr.values = true := by
  decide +kernel
theorem c371tlrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2761367619048914) c371tlrrl c371tlrrr (by decide +kernel) c371tlrrl_closed c371tlrrr_closed
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86255828671694) c371tlrl c371tlrr (by decide +kernel) c371tlrl_closed c371tlrr_closed
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 477245953) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trlll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlll.values = true := by
  decide +kernel
theorem c371trllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trllr.values = true := by
  decide +kernel
theorem c371trll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3922486272169434) c371trlll c371trllr (by decide +kernel) c371trlll_closed c371trllr_closed
theorem c371trlrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlrl.values = true := by
  decide +kernel
theorem c371trlrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlrr.values = true := by
  decide +kernel
theorem c371trlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86290202839471) c371trlrl c371trlrr (by decide +kernel) c371trlrl_closed c371trlrr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 87355340286383) c371trll c371trlr (by decide +kernel) c371trll_closed c371trlr_closed
theorem c371trrll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrll.values = true := by
  decide +kernel
theorem c371trrlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrlr.values = true := by
  decide +kernel
theorem c371trrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2760268584283599) c371trrll c371trrlr (by decide +kernel) c371trrll_closed c371trrlr_closed
theorem c371trrrl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrrl.values = true := by
  decide +kernel
theorem c371trrrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrrr.values = true := by
  decide +kernel
theorem c371trrr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2795487316110799) c371trrrl c371trrrr (by decide +kernel) c371trrrl_closed c371trrrr_closed
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 122540189248975) c371trrl c371trrr (by decide +kernel) c371trrl_closed c371trrr_closed
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3887301900061103) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 3) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3886202388452826) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 414705037
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303c83ce33f403d0cf4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 606705037
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c3ce000cffd0cf4cfd03c80c130f0f3cf3c0030f0c3f30ffc003d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1118705037
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c83ce33f403d0cf4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1182705037
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303c83ce33f403d0cf4ffd3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1246705037
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3c3cf3cf000c3c30fcc3ff0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc0f20cf4cfd3ff43ce
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 254705037
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203f83fe030403d00c3c3030f0cfd
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 446705037
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0f20ff8cfd00f433d3ff4f3cffc0c3cfcc0030f0c0330f3c00c1
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 638705037
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3c3cf3cf000c3c30fcc3ff0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0c0f20cf4cfd3ff43fe
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 830705037
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffd03c83fe030403d00c3c3030f0cfd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1278705037
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f40f20ff80c100c3c3030f003d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1294705077
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f4c3c00c3c3000f00c1
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f3bfce033c3cef0c80f2c3cb3ce
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 2574705077
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40c100c3c3030f30c1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033f3ce03cb0f20f38fce
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 8974705077
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f0103070c10c0730100c3c3030f0f01
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfceff380cfc3c83cef3f7c3203cb3ce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 10254705077
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c0f3f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c80ffd0fff4fffd3c3f433fd0fff000c1000f4f3fd
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f38f0ce0cf38f3ce3fcc800f23ccc80f320fcc80ff2
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3fc3cf03f3ccfcff033c03cf3ff3bc00f3033cc3cf
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 14094705077
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40c100c3c3030f30c1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce03cb0f20f38fce
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 15374705077
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403d30f70013004c3c00c3c3000040c1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff3803fc3383ce03cb0f2033b3ce
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 20494705077
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff4f0fd00ff40fc10fff000c1000f4303c03fc0fff00cfc00030fc0c0f0f03cfc033fc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff03fffc0fff00fcc0ff00ffc0fce0cf38f3ce03fc83ffd3c0c800f23c338ffce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1310705077
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3fc0cff0f3fc3c3f0303cfc0f3f0fc30fc3c0f000fc3f030000c3c030303c3c3f0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f4f0fdf00f7ffc1000f4c0fd0ff07f3c103f0433c13c307f0c13cf04ffc1
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff20ffc8fff2fcfc833f23cfc80ff23c3cbf032003cbc3fd00ff4c3fd3c0cbf0f2
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3fff0f03c3cf30ffcc3c3f0ffc03ff3ce3c03c33ce3c33bf0ce3cf38330f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2590705077
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c1000f4c0010030700c10c3f00001000c3f0300c0f30001
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fc3c3cf00e0cf38300fc03c803f23c3f4f032003cb03f2
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0ccc00), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 3870705077
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c1000f4f0fcfc3f000c10c0f030fc000c33030fc0c330fc
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fc800f2c03c803f2300cbc032f03f4f0fdfc3f4f032
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce0c03c33ceccf38f3cefcfc8f00e0cfcb33f23cfcbf00e
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0fc3c3ccf0f3c03ff00f03c3fcf0f
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 7710705077
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1000f7fff00c0f03c3cff0c3ff30000c3f030030c3f3f0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c00f20cf383fce3c0c8fc323c3f4fcfd3fff4ff32
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 8990705077
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d03c0400c100f0430fc000c3f0300c0f00c01
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33ce0c03c03f23c3f4f032003c8f00e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 15390705077
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f001000070001f0004f0fc000c3f0300c0f3f0fc
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4c0fdf03f7f3c1c030433c13cf04003d
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3bf3f2fc03833f23c0c800f2c03c8f3f2
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfc0f3ffcf38f03ffc0ff0f3f
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 16670705077
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c800f23c3f7f0fd3c0cbf0fc00304303c000c3f0303c3f0003d
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcffff3ffc0fc0f3f0fcfcf3cefcf3bf00e3cfcbf3f20cf38f03f
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 20510705077
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c033c3f3f0fffc3ff30000c3f030ff0c000f0
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd000f40c3d003f400c1003f030fc0f3f003c1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e003c803f20c038fc323f3f4fffd3c0c8ff32
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc303f0f0fc3fce3f038ff0e0cf38003f
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 21790705077
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8beac9ec8cf2ae3e75233cf38f9d400223ab27b233c80039d40000000060233380001800022000269233c814f9d4
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11980003820466053eb94119ab8fae50467ce3eb940020eacddd0001565c804002000048d0466000ea740023eacddd
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2799f39ce3e9e66002b8fa799815ce3e9e66ae738f8119a9f5cb200000026248000559b892046601d72c8119f1f5cb2
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8cf3ce71f3e33c815c7cf8cf2ae71f3c0003eacbc70022a7d5938008f1f564e00003ab2f1e33c800a7cf
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282182222) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721264436494) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x39ce2b9c02b9c7d54fa8075e71eae3c0a7beac1d5800280018000), (unpackWindows 4 3 5 0x8cf208cc0088000), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282182222) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721264436494) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1326705077
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f4c3c00c3c30c0f00c1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333c3fef0c80f2c3cb3fe
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2606705077
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00f703d33f7c3c00c3c3030f00c1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fe03c8cf2f3c8ffe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 7726705077
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7f3c030403df0f033c00c3c3030f0f3c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333fcf2f0c80f233c83fe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 9006705077
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f4333d0fcf4003d0c0f03c3c003040c3d
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c401tll c401tlr
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0fff8330f3c33c0cfe3fcc800f23f0c8f3fd3fff4f0323ccc833fe
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 14126705077
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc3203c8ffe33f40c100f4c3c00c3c30f0f3cfd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108
