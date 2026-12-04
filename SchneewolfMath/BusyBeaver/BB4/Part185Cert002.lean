import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c391M : Machine 4 := unpackMachine4 9747367297
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c400f10c3c43331030c43c310fcc40031003300ccc00030003000cc00f30030303031
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c0c0f00c3c0f33030cc03330003c0fce0333803ce00f0833f10ffc400c2003380033
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 9756967297
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1003c430f10cfc40031000c0000c003303031
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c033303ccc0fce00f0800ce00f380033
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 9763367297
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4031c0c4c3130300cc00c000cc0330cc
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0fe00cf033cf08fc2c308cc20f080fe
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 9769767297
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0203080f133c7cf1033003100c30300030c31
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffefff803333fbcfe30fbc3e03f83fe
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 9785767297
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0c20f080fe00c4c3100c000c03300f1
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 9811367297
noncomputable def c396tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc0000c303c0ccf030fc00f30c3cc0cc30000c0c03030cc0cf30
noncomputable def c396tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33300cc03c330f0c33c30030cc0c330c0c300300c0c33030c30c
noncomputable def c396tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196620) c396tlll c396tllr
noncomputable def c396tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4c331300c40c31c30c4cfcc000c4cccc033330ccc30f330031
noncomputable def c396tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00833020cfc43ff10c00b0cf1333c430f1003c700f1033c43cf1
noncomputable def c396tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c396tlrl c396tlrr
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c396tll c396tlr
noncomputable def c396trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0383c0e30f0833c20ff083cc200f08c0c20030b00c20c30b03c2
noncomputable def c396trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00cc0c33c3f383fce000cf03ce0cf383cce0fc3830ce00f380fce
noncomputable def c396trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c396trll c396trlr
noncomputable def c396trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcf0ff3c33cc03f3c0fcc00f3c03cc0f3300ccf0333c3ccc0cf3
noncomputable def c396trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cfc3f3f0f0fc033f0ccf00c3f030fc003c0c0fc303c0f0f
noncomputable def c396trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c396trrl c396trrr
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c396t⟩
theorem c396tlll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlll.values = true := by
  decide +kernel
theorem c396tllr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tllr.values = true := by
  decide +kernel
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196620) c396tlll c396tllr (by decide +kernel) c396tlll_closed c396tllr_closed
theorem c396tlrl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlrl.values = true := by
  decide +kernel
theorem c396tlrr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlrr.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c396tlrl c396tlrr (by decide +kernel) c396tlrl_closed c396tlrr_closed
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trll.values = true := by
  decide +kernel
theorem c396trlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trlr.values = true := by
  decide +kernel
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c396trll c396trlr (by decide +kernel) c396trll_closed c396trlr_closed
theorem c396trrl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trrl.values = true := by
  decide +kernel
theorem c396trrr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trrr.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c396trrl c396trrr (by decide +kernel) c396trrl_closed c396trrr_closed
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 9820967297
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc70031c0330c0ccf0330c00cf0030000c000c0c030c003000cc
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30b30c2c0308c0c2f030b30f10c00b00f1f00c400f10c3c400c2
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f38c3ce3cf0bf3c200f3bc3c20cf0b03c2fc30803c230f0b33c2
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000fcfcccff33ffccccf33f3ccc0f33000cf0033c3ccc3f33
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 9827367297
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf130c4031c0c40f1c330c0c033000c00c3030c030ccc
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00cc3fecffb03303fb3c23f08cc2030b0c20f0b0fe
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 9843367297
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00830f103fc40f31000c40331003c403cc03c3000cc000300030300c00ff000c300fcc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00cf00f3c0ff3003cc03f30003c3ffe00ff833fe0c0f80cc200f080fc20c3f80033
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 9852967297
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3002003080f31003c430f103c3000cc000c0c030000300031
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c03f303fcc000f0cff83ffe00f0830fe00ff80033
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 9856167297
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33003c3c200ccc3300c40f100c000c03300c2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 10240167297
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0800f03c40300330002
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 11648167297
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03083c2000c03100c000c03300f1
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 11712167297
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f0800303c40300330002
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 12224215297
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c0cd0f080333cc00cc00c0c300cc00f1
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 12224231297
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc00cc0f30cf000c0c3003c03f0
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3c203343cd0c08033
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 12224295297
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40cc0f303f000c0c3033c0ff0
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03303f43fd0f08333
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 12224303297
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0330ff43c20ccc3f10f300f13fc003030c0cf003300fd
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 12224311297
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c200cc0f100c0c3003300fd
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 12291367297
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f080ce00ccc3100c000c03300f1
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 12297767297
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303c400200c00cc30c43c2
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 12300967297
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce00cc0f100c00cc30c43c2
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 12307367297
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c3c2033803330c4f3100c033003300f1
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 12313767297
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f133c40cc00c00f00fc03cc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce0c083c20338033
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 12316967297
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc0ce0f383333fc40f133c43cc00c00cc30c43c2
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 12323367297
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cf03303fb3c23f0b0fec3c4c3103c40cc00c0c0cc3303c2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 12329767297
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c7cf1f008c3100c303003300f1
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cfcfef0f80fe33f83fe
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 12332967297
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003c0f100c00cc30c43c2
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 12339367297
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c43cc00c03f00330c31
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0330f080fe0ff8333
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 12342567297
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303f83fe0cccff133c43f130c403003303cc03c43c2
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 12345767297
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe00cc0f100c00cc30c43c2
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 12371367297
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40ccc003c430f130fc0cff0000c0c03003cc000cc
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f000cc0c330003c03ce0c0083f0200f080fce
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 12387367297
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4cf1f3c4ccc00c30300333ccc
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30cfc33003fffe0f083fe3ff8033
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 12406567297
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc4cf103c70f10fc70cc0f3300c00c303003333cc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3f333c0cc333003c3fecffb3c233083c23f08033
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 14144175297
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03343c2000c0cc00c0c3000300f1
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 14208175297
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc0cd03083c2033003100c0c3000300f1
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 14272175297
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0020f0800303300f100c0c3000300cd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14464175297
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03343c2000c0cc00c0c3000300f1
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 14528175297
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc0cd03083c2033003100c0c3000300f1
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 14592175297
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0020f0800303300f100c0c3000300cd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 15104175297
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c03000cc00f3030f0000c03030003c0000c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc033000fc0fc20033403cd00f080033
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 15168175297
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03343c200cc0cc00c0c3000300f1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14144183297
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f03340c20f0803103c400c00c0c30033000d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14272183297
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc0c203340020f0803103c400c00c0c30033000d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14464183297
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f03340c20f0803103c400c00c0c30033000d
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14528183297
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f03340c20f0803103c400c00c0c30033000d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 14592183297
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc0c203340020f0803103c400c00c0c30033000d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 15104183297
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c400cc00f3000310c3c0000c000c03030003c0300c
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0033300cc003f0030803c20003400cd00f340fc2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 15168183297
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03340c20f0803103c400c00c0c30033000d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 14083391297
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c200380f100c0c3003300cd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 14089791297
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00083c200380f100c0c3003300cd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14099391297
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c200380f100c0c3003300cd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 14105791297
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00083c200380f100c0c3003300cd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 14115391297
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c200f80f100c0c3003300cd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 14118591297
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f130370cc00c0c300330c31
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fec3f8fc2c0083c2cf0803e
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 14121791297
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c7cf103340cc00c303030c00f1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff8ffefff8cfe0f0803ef0fbcfe
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14134591297
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c200f80f100c0c3003300cd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 14080199297
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03343c2033003030c00f1
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 14080215297
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0f3c033f00ffc00f30000c0303000cc030f0
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00f08003f00cfc03cd003c40cf1003340fcd
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 14144223297
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3000fc03c2003340cc20000c00cc00cc4000c000c0303000c3000f1
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 14208223297
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00030030c0cc20033400c200f0800f1000c4033100c3000300c0c0000c00330000d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 14336223297
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc00cd0330803c2003300331000c0303000c3000f1
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 14464223297
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc40f3100330030c03c300ccc0cfc030f00f3c00330000c0303003cc03ff0
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0fc30330c03c3000fc0cc200f0803cd033c400cd03f3400c3
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14528223297
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc00cd0330803c2003300331000c0303000c3000f1
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14656223297
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc030f00f3c03330000c030300f0c03f30
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3340f31003c40ccc00c300f0c003300331
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c455tll c455tlr
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc0fc30330c03c3000fc0f030300c030300f0803cd03f340cc20000c00c3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 14976223297
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x84a525b163de000e895ef78003a250198000e894008007462c0000000ca060c78003a25002149498b00030003614002129498b18f4800018000000000600cc480001807bd200006000080e9262c
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x106007493d63de3a4a4f5ef78e9293d04183a4a4f58f7d25293d7bdf494a4f60c78e9293d0419494a4f58f7ca5293d7bdf294a4f41064a5293d00203a496c400300745b1831f294a4f60c7d25293d
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2233804209) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10652527cb63df2949f2def7ca527cb04192949f2d8f7800048f7bde000123e0c7ca527cb0198000123c0004a4b8420001492e108000006530263de01d24f5ef7807493d00003a2e06a0c7800048f
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x63de000df4def780037d30418000df4d8f780747cb7bde01d1f2e0c780037d3041801d1f2d8f78e927cb7bde3a49f2c1060e927cb63df4949f2def7d2527cb831e3a49f2e0c780747cb
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252662450123) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252576606525) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3a0e92a4a529480018000), (unpackWindows 8 3 5 0x20f7bd8f7c18f041803300030000), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2233804209) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252662450123) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252576606525) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 15232223297
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fc00cd0330803c2003300331000c0303000c3000f1
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 15296223297
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3000fc00f30330803c200fcc0331003c4030c000c030300033000cd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 1 3 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14144231297
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c03000ccc033000f0000c300300c0c300f0
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc700f1c0f30c3cc003c4c0f1
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0b03c230f08c302c03340302c0c0803c2
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003fcc003c3f08cfc20ff08003f
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 14208231297
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccc0030300c0033300f0000c03030003c0000c
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1c03c403f1c0fc70031c0f30c3cc000c400f1
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c2c0308c0c200f08c302c03340302c0c0800c2
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff3000c003f003fc3fc203f0b0fc233f080003
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 14272231297
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33703f130fc700f130f3000f100fc403cc0033300ccc03c000300c0c000f00c03303cc
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ff0ff0b0fc233f08c00330f0803c2c0f0b0302c0008030230c080fc2
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 14336231297
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33703f130fc700f130f3000f100fc403cc0033300ccc03c000300c0c000f00c03303cc
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc003f003ff00030ff0800033000f0fc230f080fc200f080302c0c08c302c0f08cfc2
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 14464231297
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3000c003f00f0800cd00c080fc2003c400cc00f3000f0000c030300c03003f1
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 14656231297
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3003000fc0fc200c0803c23000c03f100f3000f10c03000300c0c000f00033000cd
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 14976231297
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd00f3000f100fc4300c000c03030003c000cc
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff033000ff303300f080fc2300ccf033
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 15232231297
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0330c00c0c03000ccc03c0000c000c03030003c3000c
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cdc0fc4c3f10033700f1c0f30c3cc003c403f1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c20c30803c2c0f0b00c2c0c08c30200308c0c2
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff300cc003f003fc0033c3f08cfc20ff0b0033
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 14144239297
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cc0c03000ccc033000f0000c300300c0c300f0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc700f1c0f30c3cc003c4c0f1
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f080fc2c3f08c3c2c033403c2c0f0833c2
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff003f003fcc3033000c0303c0c0c003f
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 14272239297
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c03f03083c2000c0f1033400c00c0c300330002
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 14464239297
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3300ccc0f3c033f00ffc033300fcc00c30000c030300f0c030f0
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0f03000fc0c3f03f3403c2003340ccd00f340303
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14528239297
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc31033300031030303ff00003000cc0f3c03f300c3c03c30000c030300ccc033f0
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f000fc030303c0c0c3f0000c00c200f0803cd003340ccd03f340c03
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14592239297
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc003c433f00ffc000cc03cc030f0000c0303000cc03cf0
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f03000fc033f0300803c20033403cd03f340303
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15104239297
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400059b3281339315da8d0ce480715d0339315c57400000ecd9980000bb36660003000371400000000600ce48000180000d66cdc50ce48076a34
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x726838ae36dc9a2e2b8db019c3b3533c0672ecd4cf7268000e36c067000048f000c01d9aec0000065302019c38aec940672e2bb250000d994c0800345766bb
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27648867109) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x115d803b59b38ae201c57668ecd5c5638ac0018000), (unpackWindows 4 3 5 0x19c67240030000), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27648867109) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 15168239297
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc000cc033303cf0000c030300c3c033f0
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03ccc003f00cfc03c20033403cd03f340333
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 15232239297
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fc0cc200f0803330033000f1000c0303000c3000cd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14144255297
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c03fcf0b0fd0f08fc2c3c70cc03c4c0c00c0c3003300fd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 14272255297
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0b0030f0b0fd000b3c2c3c70cc03c4c0c00c0c3003300fd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 14464255297
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f43c2c00c0cc00c0c3030300f1
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 15104255297
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c330ccc03c4c0c00c0c3033c00cc
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3f0b03300fc3c2c3f43fdcff73c2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 14086663297
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403dc330c3100c0c300333c31
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce333b3c203f70fd0f08fc2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 14089863297
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c70cc00c0c300333c31
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00e333b3c2c3f40020f08fc2
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 14093063297
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccce00ff3c2c3f43c23f08c3d03c70f1c33003030c00ccf0c40fd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 14105863297
noncomputable def c482tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf00cfc00f300fcc030f00f0c00330000c03030030c03330
noncomputable def c482tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff31003c4f331fccc4ff31fc0c4fc31003300ccc3c0c7fc31
noncomputable def c482tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c482tlll c482tllr
noncomputable def c482tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03dfc0f4fff1fffc4303dff3c4f3f1fc3c40cf13f3c7f3f1
noncomputable def c482tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd3c3f4ff3dffcf400fd3ccf7f33d3f0f7fc3d0ccf43f3d
noncomputable def c482tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c482tlrl c482tlrr
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c482tll c482tlr
noncomputable def c482trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd3fff4f3fdfcff40ffdff3f403fd033f43cfd3f3f433fd
noncomputable def c482trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0eff03bf00e030383c0e00038300e000080c0200f08f00e
noncomputable def c482trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c482trll c482trlr
noncomputable def c482trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce0f33bff0e0c338f0ce03c383f0e0cc38f30efcc38ff0e
noncomputable def c482trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cffffce000fc0c3ffcf383fceff33833ce3cf38ffce
noncomputable def c482trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c482trrl c482trrr
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c482t⟩
theorem c482tlll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlll.values = true := by
  decide +kernel
theorem c482tllr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tllr.values = true := by
  decide +kernel
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c482tlll c482tllr (by decide +kernel) c482tlll_closed c482tllr_closed
theorem c482tlrl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlrl.values = true := by
  decide +kernel
theorem c482tlrr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlrr.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c482tlrl c482tlrr (by decide +kernel) c482tlrl_closed c482tlrr_closed
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trll.values = true := by
  decide +kernel
theorem c482trlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trlr.values = true := by
  decide +kernel
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c482trll c482trlr (by decide +kernel) c482trll_closed c482trlr_closed
theorem c482trrl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trrl.values = true := by
  decide +kernel
theorem c482trrr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trrr.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c482trrl c482trrr (by decide +kernel) c482trrl_closed c482trrr_closed
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 14109063297
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f130f7c3df3c00cc00c0c3033c3c31
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3f0f08cce0ff4ffdfff7cce
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 14118663297
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f803f03f43c233f80f130f40cc00c0c30f0c7c3d
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 14121863297
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c4cf1f3c40cc00c303030c3c31
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 14125063297
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe00fc3c233f7cfd33fbc3d03c4c3d033003030c3c30f0c40fd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 14134663297
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c3100c0c3003300f1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfef3fbffdf3f43fd3ff43c2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 14141063297
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f1c3c70cc00c0c300330ccc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0ffcfc2c3f43c2cf08cfe
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 14083471297
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00fc0fd0f08c0e03300f100c303030c0cf1
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 14089871297
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303803fcf0b0020f08fc203f40f1c3c40cc00c0c30c3330fd
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 14105871297
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c20038c0e03c40fd00c0c300330002
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 14109071297
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230380f100c0c3003300fd
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 14115471297
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f803ff3f43c230f80f103f7c3000c0c300330cfd
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 14118671297
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f4cf1f3c7c3d0333c3100c303030c00f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fe3ffbffef0f8cfef0083c230fbcfe
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 14121871297
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233c7cf103f40cc00c303030c00f1
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffefffbcfe30fbc3e33f83fe
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 14131471297
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230f80f100c0c3003300fd
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 14134671297
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230f80f100c0c3003300fd
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 14137871297
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f08c3e03f80f100c0c3003300fd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 14080279297
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f43c200fc0f103f7c3000c0c300330cfd
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 14080295297
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b9335cd6e0cc480735b84b9201cd6e0cc4cd735b8000c000d85000300735b000000000600cc480001804b9200006000034d735b0
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe6b8993312b9add312e4ae6b74c0000000ca04cc48e6b74c000cb9ad910cc4800374c4b92000dd312e48e6b74c
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820426308) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194c080662e6b9a5625cb9ae695c972e6b9a5019839ae6958970e6b9a50198000e69589700039a5725c000e695c970e6b9a5
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c974d734af725c01cd2bc0664d734af625d35cd2bc06600734af0198000123d897000048f725c000123d89700734af
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81203970) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48674969) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980735cd639ac0018000), (unpackWindows 7 3 5 0xe4b989700cc4b9266240030000), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820426308) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81203970) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48674969) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 14144303297
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f1303c403f1003c703cc30f3300f13033000ccc03303030000c300300c03003cc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ffc00fc00ff3000ccfc20ff08003f03f08c3c20cf0803c2003f700fdc0f0b0fc2
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 14208303297
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3000ccc0333000c000c0303000030300c
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc400f130f300031c00c700f1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c502tll c502tlr
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc003f003fc000333f083fc23000c0fc2c0f08c3c23030b00fd0030b00c200f0b0fc2
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 14272303297
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f130fc700f130f3000f100fc700cc00f30300c000c030300033303cc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fcc00333f083fc2000fcc3c203f0803c2c03f70002c0f0b0fc2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 14336303297
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc400fd00fc400f1c03c703f1c0f3300cc00f30300c000c0303000330c3cc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fcc0030000f0003000ff0fc233f08c3c200f0b03c203f083fc2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 14464303297
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f003fc0fc2003f403c23000c03cc003c4300c000c030300033003f1
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 14656303297
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00ff3000c03c203f08300300fc403cc003c4300c000c030300033000fd
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 14976303297
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff033000ff303303f08c0333c0cc00fd003c403f10033000300c0c0300c00f3003c2
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 15232303297
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0330300c00333000c000c0303000030c00c
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f703f130fc700f1c0f30c3cc003c403f1
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0b03c230f0830c20030b00c23030803c2
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc003f003ff003333f083fc2000ccc033
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 14080311297
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03f43c2033003030c00f1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 14144319297
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c20f0c0f100c0c3003300fd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 14464319297
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0fc3000fc03c2003f40ffd00f0c00f1003300ccc0cfc000300c0c00f300ffc00cf1
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 14528319297
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3000fc00fd0330803c2003300f31000c0303003c3000f1
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 1 3 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 14848319297
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0f0b0fdc3c40fd33f4cccf3300cc00c0c30c3300f1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0fc3ffcffcff3ffcc3f33f0bfc2cfcc03f
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 15104319297
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1923e145e340000038516461d50d00001a2435a5c00093ca000060000d2140000000000c00648d0000030035a5c00002830000685165214
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x214591405e79d0093d4840000000031405e79e3e145e747543400093da0649e3e145e7449e78f85179d1279d0093d484
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110556756859460) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x79d50000934fd435a00000903006480000343c00004591460279d50024f84d5235a0093e15d0000000c51809a5ca00000903
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48d6800035e1c01920e144d671923493e145ad279d24f8515349e7893e1751de79e24f85d470001800e1452de79d24f85153
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110630387866951) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1726576910645) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x24f8400e18516438510093c00090000c0000), (unpackWindows 13 3 6 0x1e79e49e78649e79e75279d48d68d69779d50019275434648d000180000), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110556756859460) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110630387866951) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1726576910645) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 15168319297
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ba63aadd50cc980037549ba6000dd50cc98eab754000c000d8500030eab64400000000600cc480001809b9200006000032eab644
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19370eabacd64dc000ea95d370003aa501983aaeb340002eab8999ba6baadd50000000328100003aae2640660003aa5
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 878772402004) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64dc01d66bd937000048f74dc000123c06600759af00000194c0800055713020198baaeb359372eabacd74dcbaaeb34066000048f
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26e9d5755bb332601d56ee6e980755bb332755d56ec00300755b3019955d66bd93755759af74dd55d66bc00355755b3
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007629257135) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007644158669) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80755d563aac0018000), (unpackWindows 7 3 5 0x1374ccc9ba6e64dc03300030000), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 878772402004) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007629257135) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007644158669) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 15232319297
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0330300c00333000c000c0303000030c00c
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030b00fd0030b00f1c0f30c3cc003c400fd
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0b0fc233f08c3c20c30803c2c0f080fc2
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fc003f003ff03f3c00ccc03300fccc3f3
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 15427367297
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080ce000cc3100c000c03300f1
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 15491367297
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc0c20f080ce00c4c3100c000c03300f1
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 15555367297
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c2033800330c40f100c000c0330002
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 15619367297
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080ce000cc3100c000c03300f1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 15747367297
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080ce000cc3100c000c03300f1
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 15811367297
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fc0c20f080ce00c4c3100c000c03300f1
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 15875367297
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c2033800330c40f100c000c0330002
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 15939367297
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080ce000cc3100c000c03300f1
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 16131367297
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f080ce00ccc3100c000c03300f1
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
