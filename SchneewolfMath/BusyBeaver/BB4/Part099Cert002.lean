import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part099
noncomputable def c394M : Machine 4 := unpackMachine4 25388664817
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc3200c8c3200f800d03340c100c03f00f043cd
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe03cc3fe33fbcfe3ff83f3
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 3631864817
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f04c0010030700c130fc00001000c003f0c0fc30001
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30c03c00fec03f800f3c0f34c3cd0ff04000d00f340032
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 6191864817
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc300f000c800fe300cc0fc10003403f0000c030f00030403cd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 10031864817
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0032003f800f303f04000d000c003f00030403cd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 16431864817
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc13c00400c1c03040001c000703f0000c003f0f0fc3c001
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30c0fc00fec03f800f3c0f37c3cd3ff04000d00f340032
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 24111864817
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc0032003f800f303f04000d000c003f00030403cd
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 25391864817
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe00ff803cd03f340032003040fc1000c003f003fc0000d
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff0c0fc00ff003cc03f303fcc30ff
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1094264817
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc032003800d00c00c10f040cd
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1103864817
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e00cc00d00c00c10f040cd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1126264817
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3033403200f83c100c0c30030400d
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1135864817
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e30cc00d00c00c10f040cd
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part099
