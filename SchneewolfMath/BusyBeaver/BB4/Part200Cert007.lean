import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c677M : Machine 4 := unpackMachine4 7916647297
noncomputable def c677tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x173971df6144480e5c77d8511002171df614445ce4c77d8511203931df614444ce5c77d851120393007614440084c77d851113393007614440000000000c000213007614445ce4c01d8511133931df61444
noncomputable def c677tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x203931d86cd510085c761b354533931d86cd51000000003140402131d86cd515ce4c761b354485d400761b803975001d86e0084d400761b805d48001d8513205200076144c3935001d86e01481400761b80
noncomputable def c677tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 339886539674700) c677tlll c677tllr
noncomputable def c677tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x148130000131e4d48000004c7884d100000b0e5204c00001c080000003147020084c0003445a05201d86cd514d12c00001c0935201d86cd515ce5c761b354603971d86cd515d480761b354604d300000702
noncomputable def c677tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3933986cd5d3885ce61b3574e80e5c761b44d8000861b3574e2133986cd5d3802171d86d1364ce5c761b44d973931d86d1360002000c54c7933931d86d13680e4c761b44d973971d86d136
noncomputable def c677tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568584950518558) c677tlrl c677tlrr
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338199105162577) c677tll c677tlr
noncomputable def c677trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xe5d100760b6e2133986cd4dd8e4d100760b6e4d12c00077d89744b0001df622174401d82db885ce61b3575e3973986cd5d7884ce61b3575e5203986cd5d38000861b3575e3933986cd5d79480e61b3575e
noncomputable def c677trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3147200c84d10001d82f2175186cd7608e5d461b35d825205186cd760975200001d37e2135186cd7609480e61b353762173986cd4dd8e5ce61b353764d48000074df8e4d461b35d82
noncomputable def c677trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251575053538166) c677trll c677trlr
noncomputable def c677trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x203936cd74e530085db35d394d33936cd74e53814800007613c02136cd74e535ce4db35d394d48130001d84f4d4800007613c85d10077d82f2134401df60bce4d10077d82f3974401df60bd75200001d84f
noncomputable def c677trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2175001df818ce5d40077e063520500007818c84d40077e0633935001df818e05206cd74e53213500007818d35206cd74e535ce5db35d394e03976cd74e535d481b35d394ce4d40001e063
noncomputable def c677trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338200435838547) c677trrl c677trrr
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 251586299418671) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 252674565166926) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x77c761b0076186cd0001c00c50000c0000), (unpackWindows 28 3 6 0x8148175204d48203975ce5d33970085d48143975085d43935084d45204e03935ce4d33930084ce5d121744e4d121345480e3973885ce3933884ce000200000), c677t⟩
theorem c677tlll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlll.values = true := by
  decide +kernel
theorem c677tllr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tllr.values = true := by
  decide +kernel
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 339886539674700) c677tlll c677tllr (by decide +kernel) c677tlll_closed c677tllr_closed
theorem c677tlrl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlrl.values = true := by
  decide +kernel
theorem c677tlrr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlrr.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568584950518558) c677tlrl c677tlrr (by decide +kernel) c677tlrl_closed c677tlrr_closed
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338199105162577) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trll.values = true := by
  decide +kernel
theorem c677trlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trlr.values = true := by
  decide +kernel
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251575053538166) c677trll c677trlr (by decide +kernel) c677trll_closed c677trlr_closed
theorem c677trrl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trrl.values = true := by
  decide +kernel
theorem c677trrr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trrr.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338200435838547) c677trrl c677trrr (by decide +kernel) c677trrl_closed c677trrr_closed
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251586299418671) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 252674565166926) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 7916647337
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ef3cbc32fcc83f2fc3030c3c30c0c00c000cf0300f1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83c3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 7916647377
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c403230c8f0c00c03300c33f0c
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200f83f2fcc8cf2f3c8ff2
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe0cf8f3efcf8cfe
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 7916647397
noncomputable def c680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c8f0cfc300f13033c0c00c0330003030c
noncomputable def c680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803e33cbcf20cc8f32fcc83f2
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c680tll c680tlr
noncomputable def c680trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c680trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03c0cf0f0c00f303cccf
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tll.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tlr.values = true := by
  decide +kernel
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trl.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680trr.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 7916647457
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbcf13fc7ff1fcf00f100c033c3cf0cf1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffe0f0cccff3f83fef0f80fe33f8ffe
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 7916647477
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e0fc8cf2f3c8ff2f0cbf3c03c433c00c03303cf3f32
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3c3333c3cf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 7916647537
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00c00f00fc0f3c
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc80f10ff0ffcfff03f1
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c683tll c683tlr
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3c3c33ffbffe333fcfe03f8cfe3cfbff230fbc3efcf83fe
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 7916647577
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83f203cbcf2ffc80f1f0c8f3c00c033cfcf3f32
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0f0cccff33c3fe3ff8cfefcf80fef3fbffe
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 7916647597
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f130c8f3c00c03300cf3f3c
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200f83f2fcc8cf2f3c8ff2
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe0cf8f3efcf8cfe
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 14316647297
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2c00c83032fc0c800f1000c0300cfc03300f1
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ffb30fe00ff8f03e30fcbc3f2c00f830fe
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f0c0fc3c3f0cc0c3f0ff8c003f000fc0c3
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ff00ff3c3ffffc30ff0f3fc33ff0c00ff
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249795) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 2) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249795) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 14316647337
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbc0c00c000c30300f1
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333fcffe33fbcfe0ffbffe
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 14316647457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230f80f100c3c3cf0c7c32
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333fcffe33fbcfe0ffbffe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 14316647497
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fbf03200fcbc03e003c7c032000c3303cfc0f33032
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff03f0fc0ff3c3fcf0c300ff8f003fc00ff0c3
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 14316647537
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0c8ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff83c333fbcfe30fbc3e03f83fe
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 15596655217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef037c320fc8cf100c303003c7cf1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83c333fc3fe03f8cfef3f8ffe
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 20716647237
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fcb00f1fc0c803f20cf3333cc000c3000c3033000f1
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc33c3ff0fc333f0c3fc3c0ff8c3fe0c3fb30fe00ff80fc3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 20716647277
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f8303ecc0fb03f2fc0c803f230fcb00f1ccf3000f130f30003000f3303cc0cf30f032
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0ff0c3ff30ff0ff0f0fc333f0f3fc330ff803fec0ff830fec03f8c0fecc3f80fc3
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 20716647337
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbf32f3c80f13f33fccf0cbf0c0c30f0c30300300cc000cf0303cc
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff0f0cffefff8cfff3f80fe33f8f3e30fbc3efcf83fe
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 20716647377
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f130c8fcc00c03f00f33fcc
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffcbcf23ccbf3233c83f2
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff030c3c303ffcff
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 20716647397
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f2ffc80f20fc7c32fccbcf2
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c696tll c696tlr
noncomputable def c696trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe3cfbf3e03fbcfe
noncomputable def c696trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f0f0c33f3cfccff
noncomputable def c696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c696trl c696trr
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696trl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trl.values = true := by
  decide +kernel
theorem c696trr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696trr.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c696trl c696trr (by decide +kernel) c696trl_closed c696trr_closed
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 20716647477
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c03fc3ff00f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333fcffe33fbcfe0ffbffe
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 20716647497
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230fbc3efff00f100c03fc3ff3c32
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffef3f83fe3ff83c3
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 20716647537
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f1f0c83f23ff3ffc00c03f00ff00f1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83c333fc3fe03f8cfef3f8ffe
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 20716647577
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c03fc3ff00f1
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3c333fcffe33fbcfe0ffbffe
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 20716647597
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83f1f0c83f23ff3ffc00c03f00ff00f1
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe33fbcfe0ff83c3
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1519847257
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c730f1303cb0031000c0c0303003000f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f300f0c33f33c300ff8c3fe0cf0c0fc3
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1519847457
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfcc03c30cf30ff8c0fe00ff80fc3cc3c400f10c3c4c03c000c0c030cc0c403f2
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 2799895217
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33700dc3c73f1cc37031ccc433000c0c303cc00f1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf303cf0f333c0fe0ff83f2cf34cf23fc83c3
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 2799975217
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43f1c0f40fd3fc303100c0cf00fc00f1
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f333c3cf03f83fecff4cf20fc83c3
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 7919847237
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c0fe0ff8c0f0fc430c03c43f000c00f000303f2
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 7919847257
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c0fe0ff8c0f03c80f10fc430c00c000c00c43f2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 7919847337
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c3f203f830c00c000c03c43fe
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 7919847357
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3fe0f0cf0f0fc80f103c830c00c000c00c40fe
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 7919847377
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a5ca0400452ee9440000000ca0511d668a944000000006000004b34ba04474002a510004006e944
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10374a3991160003eba44599a5fae80000dd2ca200014b94e08004006589e00114b962780005dd2ca2
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c710tll c710tlr
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ea32cd157c088806e64b02234bb992c088d2fdd3302239a5dc5c088807dd330010a96691e3a8800050f0001729d00c0003a5940344759a5e3d80888152cea0223454b3a911d00038f60000329d00c0888003717
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1172121830) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xa96734bcb34bba4374a8a90152a5dc01bb345000aa5ca01940018000), (unpackWindows 4 3 5 0x447404440040000), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1172121830) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 7919847397
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c0cc303f0c30c3cc00c0c03cc30c033e00fc8c03e300c8003000c3000f100cc803fe
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 7919847477
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c8f3233c833c00c033000f00f1
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cc0f03f83fe0f0cf0f
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 7919847537
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3fe0f0cf0f0fc80f10fc403c00c00f00cf00fe
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 7919847557
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c3f203f833c00c003c03c43fe
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 7919847577
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0ff83c33c3c0f20fc833c00c003c03c40fe
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 7919847597
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c30cfcc30f30030c30c0cc300cf803f2300f800f1000c0033c300c803fe
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 9199895217
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c3f203f800d00c00f10c343fe
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 9199975217
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3fe0f0cf0f0fc803d0cf40f100c00f00fc40fe
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 14319847237
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fff3fe0cff8f3fe03f0c03f23c3c7f0f1fc0300030f00c0f00c003c403fe
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 14319847277
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c30c0fc30c30c03fecc00f30c3300fbc03200fc800f1000c0f00c300cbc03e
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 14319847297
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ffb03fe30ff8c03ef0fcb003e00ffb03f2300c803f2c03c400303c03000f1c00c8c3f2
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ff3ff0c30ff0ff0ccfc3f3f0f3fc303f0c30c3cc30cc0c30c00f3003f030f0fc3
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 14319847337
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00fc803fe03f0cf00c000c0000c0c03000f1
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 14319847377
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e00fc8c03ef00f8c032000c0f00c003c7c032
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf0c303f0c30c300ffb30033c00f30c3
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 14319847477
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc03fe03f0c30ff003c7f032000c0f03cfc0f003f2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 14319847497
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f803f2300f8c032000c0f03c003c7c032
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff0c303f0f30c3cc00ff0030c30cf0c3
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 14319847537
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff033fc3cff00ffc0c3f0f0fc000c00ff03c0f003fc
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0fc30c3fc33ff03fc803fe003c40ff100fc80ffe
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 14319847597
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x30ff00ff80fc3003c400303c0f003f2
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 15599855217
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fff3fe0cff8f3fe03f0c03f23c037f00d3c3c40030f00c000f1fc3c403fe
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 20719847237
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83c330fc0f10fc80cc00c000c0f300fe
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 20719847297
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc40cc00c00f00fc03cc
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0ff83c300fc0ff
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 20719847337
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0ff83c33cfc0f10fc80cc00c03300f300fe
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 20719847357
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3fe0f0cf3f0fc80f103c83cc00c00cc0cc40fe
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 20719847377
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x888172cb2000037cb2880005df2ca200100196278000006538200015b94e0800456e589e0000000ca05116000b96c44599aae5b0004006f944000000006000004b35ba000115bbe51000066b7281
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2235bbd92e2cdcb355df0010b966b1c088800379702239adde5c088806f64b0000f96500c0000ca74030001729d00c0040df28e64458000f6f911666b7dbe001177ca39a2cd800058f
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36731038898) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xb96735bcb35bbe437caab90172adde01bf355800badca01940018000), (unpackWindows 4 3 5 0x22288b00040000), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36731038898) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 20719847397
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff830330fc0f20fc83cc00c00cc03c40fe
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 20719847537
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0f10fc40fc00c03f00ff03f2
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 20719847557
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83c330fc3f10fc83fc00c00fc03c40fe
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 20719847577
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe0f0cc3f03c43f200c00fc0ff00fe
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 20719847597
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe0f0cc3f03c43f200c00fc0ff00fe
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 21999895217
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0ff83c33cfc3cd0fc80f100c033003340fe
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 21999975217
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0fd0ff40f100c03f00fc43f2
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 1539071257
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c00c303f0c000f000340032000c000cc003c403f2
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 1539135257
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd00f703d03c4031c0c70f10f300cc333000c00c0c303030fcc
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf3f0c3c3cf0c0cfcfc8cf20fc80f20ff73fdc3c8ff2
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 1539151257
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf00f3c03c3003c803f203f0c00f1000f400cc000c0000c000c43032
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 1539159257
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f2c0fc8c3f2003c700f1000c000ccc0330003d
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf0ff0c03cfc0f3f0fc33000c300303f0ccfc3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 1545447277
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0003c00cf00f0c000e0030c0fc3003c800f1000c800cc000c0000c000c403f2
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 1539063437
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f003c00c0c30f0c0c3c
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10037ffc0ff33fc3ff0031
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f2c334ccdf3370f2
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcf0cfc3ff0f0cf
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 1539079437
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f003c00c0c30f0c0c3c
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffc0ff33fc3ff00f1
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0cff2f3343f2cfcbff2
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 1539095437
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf033c3cf0c3cffc003cf0f3cf0fcc0cf00cc003030c3c303cc0ff0
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033ffcd0f34fcd0fc8ccd03c40cd3ff0cfcf3f03fcfff3ccd
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1539103437
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3f3cf0f033c3cf00fc
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430d3c37f0d0034c0d00c433103c7c0d
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc83c3033ffcdf3343cd3f340f2
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1539175437
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc0fc003c00c0c30f0c0c3c
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f20f0c0cf03f4cfdfff00f10fc7cfd
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 1539183437
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3fffd0fc83c3f3f43fd0fc40fd33f4ffd
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 1539199437
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f003c00c0c30f0c0c3c
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ffcf3f03fccff3ffc
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c752tll c752tlr
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfff0c0cf0f3f3c3ffc83c3cfc8cfdf3f43f23fc8fc3
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 1539063457
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c3c803f203f0c00f1000c000fc300c4300d
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 1539079457
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f20c03403f2c0fc800f1000c000fcc03f300f1
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf0ff0c03cfc0f3f0fc3c000cc00303f0ccfc3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 1539119457
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0fc30003c300d000c000fc003c403f2
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 1539159457
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f2c0fcbc3f2003c700f1000c000fcc03f0303d
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3ff0c03cfc0f3f0fc3f000cf00303f0fcfc3
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 1539175457
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3cf00fc80fc3003c40030003f0303d
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 1539183457
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd00fc40ff10c0f40ffc000c000fc00ff000f1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03fc80fc300f3c3ffd00ff433fd03ff403f2
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 1545447477
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fc8300e03f0c00f1000c000fc300c430f2
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 1558247497
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x441e000f2a51078f33ca90221965df5000000032810001965ea860f566799b000103cb2f000880003794000000006020f5000018083d401e66c00044f2cbc0
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11078f2c55f441f3cb157d107800050f0010019607c00432f581f022199e58f80000ca740300000194e0800032f5382022001e58f80005ea7403
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1170327420073) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x199e403ce59765eb3ccc799cf2c1e5801940018000), (unpackWindows 4 3 5 0x220883c0040000), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1170327420073) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 1561447497
noncomputable def c761tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f30fc0cf003cc0f333c0fc00f0c3c033000c3030ccc33f0
noncomputable def c761tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f203cb3f13fc70f233c40f1c3c7331cff03313cc43f1
noncomputable def c761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c761tll c761tlr
noncomputable def c761trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc33c0c303cc0c0c3c00f3ce000f0ce3fc80ce0f38c03
noncomputable def c761trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcf0cfc3c03cf0f
noncomputable def c761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c761trl c761trr
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c761t⟩
theorem c761tll_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tll.values = true := by
  decide +kernel
theorem c761tlr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tlr.values = true := by
  decide +kernel
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c761tll c761tlr (by decide +kernel) c761tll_closed c761tlr_closed
theorem c761trl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trl.values = true := by
  decide +kernel
theorem c761trr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761trr.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c761trl c761trr (by decide +kernel) c761trl_closed c761trr_closed
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1590247497
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e080003f793820000000ca0400075fbca14522000fac6916007dbbc00103ebf741979000058c0000000060291600001800228000e25008a75fb8e4
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11488faf66f8b2e000e5dd148800060f0010019687c0043f79a1fbc96000100c0000ca74034210000100d684000040392d0000100c0006f27403
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37044606918) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1f7afdbf791f5e01940018000), (unpackWindows 11 3 5 0x1165c08a32f2452348b2f25c9685a1084200040000), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37044606918) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 1593447497
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc8ff10fc83f1c3c4cf1cfc73fcc3f03fcc0f0030c0c003c03f00f1
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccfcf0cc030f0c0030ffb3fec00cfc3
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 2819055277
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0003c00cf00f0c03f20030c0fc3000c8000d003340031000c0000c003c400f2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 2) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 2819055477
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c03f203f0c00cf0003400cd000c0003c003c43032
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 2819055497
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2cf34cf2c33700d03343cdc3c703103c40fc00c003c0ff000d
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf3f0c3c3cf0f0033fc8003300cc0f
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 2822271217
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3cf000380fc3003340030003c403f2
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 2854271217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c003e03f0c00cd000c03030003c403f2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 2819135277
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c803f2003f700fd300c800f1c03c4300c000c03030c00c7003d
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f3cc3cf3003cc0cf00f3f0fc333f0c33c330fc830c303f0c3fc3
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 2819135477
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33c03cf03f0cf03200fc830cf003f400f1300f4303c000c33030cc0f0c0fd
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 2854351217
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c03cf3c0f803f20c0fbf03e3c3f400fd0c3f7f030000c0f030003c7f0fd
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 4102247257
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cf0033803c303f0c00f200fc80031000c0000c003c4000e
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 4102247457
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c00ce03f0c00f1000c0003c0c0c403f2
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 4105455217
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3cf003380fc3000340030003c403f2
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 4134247237
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0fc300f3c00fe00fc833f200ff8c0f10c33000f1300300030c00c0c0300c03030f1
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 4134247257
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00fc800fe03f0c00f1000c0300c300c430f2
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 4134247277
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300fe0030cc3f200fcb03f2003f80032c00c800f1000c0300cc03c4c032
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f3cc3cfc003cc00f00f3ccfc30ff0c0fc33030c30c3c3f0c000f
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 4134247297
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fec0fc8c3f2003fb00f1000c0300c003c403f2
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf0ff0c03cfc0f3f0fc3c000cc00303f0ccfc3
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 4134247337
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c00fe03f0c00f1000c0000c0c03003f2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 4134247397
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c00c303f0c000f000c803f2000c0300c003c400fe
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 4134247457
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c03cf3c3f800fe0c3fbf0fe003c4f031fc0c4f03c000c0303cfc0f003f2
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 4134247497
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f2003fb00fec03c403f2000c0303c003c703f2
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf3ff0c03cfc0f3f0fc3f000cf00303f0fcfc3
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 4134247537
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff003fc0cff00ffc0c0f000fc000c003f003fc030fc
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03ff80fc300f3c00fe03fc403f203fc803fe
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 2) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 2) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 4134247577
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3cf003f80fc3003c400300c0f003f2
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
