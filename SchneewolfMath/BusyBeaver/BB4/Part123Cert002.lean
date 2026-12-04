import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part123
noncomputable def c252M : Machine 4 := unpackMachine4 827425297
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7bde39db1b22f78e76c6c8bde002b1b1ef7806ac6c8bde01ab1b309880039d8c562000e762a438000180000000006012438000180002200030d1ef7800ac6c
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc5480000e08002000068e7e2a01ced15f8a800354dc2480000e0b0920003b1dc548000ec7400000032018e120000805f8a80002017e2a00014363848073b45
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75042876524) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8bde056df88117815b7e27bf039db75a2fc0e76dd67bde056df8a2fc000add67bf001ab75811c0e76da68e1201da249f8a80768927bf0002b75a2fc006add6
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1efc0073adb8bf001ceb6c11c00004837bf00002aadefc0003aab8bdf3b6df88117cedb7e28bde356df881178d5b7e27bdf3b6df88008cedb7e2
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036083682) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 55442) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73b007300d400280018000), (unpackWindows 12 3 5 0x47117e1efc3f15002208be2f7bdef8e138a930920000), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75042876524) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036083682) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 55442) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 827433297
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c13307cc1f030c0100c0c3030300c1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0330ccf333f3c803e03cb0f233cb03e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1083377297
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec0cc03203343cd03c80010304cf000c0c30303000d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1083409297
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30cf80f200fb0330304c0c3c30cf000c03303fc03cd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1083425297
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc33203c803e30300c100c0cf03fc03cd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1083457297
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c1c304c3df3c0c0c00c0c3033c3c01
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0cf03203cb0f2cff4ffd33f7cfd0ff7ffd
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 8955361297
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf300f80c103c8c0c00c03303c3033e
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1083473357
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f40f200f830100c0c0c03300c1
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 15419409397
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0400c1cc007330c0c0043301cc03333300c0300330000c330300ccc0330c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f000fc003e00cf8c03f033c800f2303c8cccd303340ccd300c8ccf2
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 15419489397
noncomputable def c261tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xf1cdbbb2400015000736a8076af00073b24af6af00073b24ef6af00073b240000f00000b24ad6af00000b24ad5470000018000000000001800554700000180000001cdbb180056af00073b24
noncomputable def c261tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xaf7af00e6db44ef7af00e6db44ad7af00e6db44ed7af00e6db44077af00e6db44002af00e6db44003af00e6db44ad6af00003b44ad6b5000736a8ed6b5000736a8ed6af00003b44057af00e6db44
noncomputable def c261tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 95335389542056) c261tllll c261tlllr
noncomputable def c261tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xed7b51cdbbc54077b51cdbbc54003b51cdbbc54057b51cdbbc54ad7b51cdbbc54076b51cdbbc54af6b51cdbbc54ad6b51cdbbc54002b51cdbbc54056b51cdbbc54ed6b51cdbbc54ef6b51cdbbc54
noncomputable def c261tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x76b500e6ddd5af6b500e6ddd5056b500e6ddd5ad6b500e6ddd5ed6b500e6ddd5ad6aa0000399d0000000e6ddd5000009b763201ef7b51cdbbc540000000003201002aa0000399d002b500e6ddd5
noncomputable def c261tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3087107012410452) c261tllrl c261tllrr
noncomputable def c261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 90678475860) c261tlll c261tllr
noncomputable def c261tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xaf7b500e6d559ef7b500e6d559ad7b500e6d559ed7b500e6d559077b500e6d559002b500e6d559003b500e6d559ad6b5000035590001500000559ad6b500000559ed6b500003559057b500e6d559
noncomputable def c261tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xaf6bd1cdbb561ef6bd1cdbb561ad6bd1cdbb561ed6bd1cdbb561076bd1cdbb5610001d1cdbb561002bd1cdbb561ef6b500073559076b500073559af6b500073559000151cdbb559056bd1cdbb561
noncomputable def c261tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 95335389541721) c261tlrll c261tlrlr
noncomputable def c261tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x41cdbb48e0000000009792ad6aa00000382000040000048ead6aa0000048eaf7bd1cdbb561ef7bd1cdbb561ed7bd1cdbb561057bd1cdbb561ad7bd1cdbb561077bd1cdbb561002aa00000382
noncomputable def c261tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xaf7b500e697aaef7b500e697aaad7b500e697aaed7b500e697aa077b500e697aa002b500e697aa003b500e697aa056b5000097aaad6b5000097aaed6b5000097aa057b500e697aa
noncomputable def c261tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2608240530) c261tlrrl c261tlrrr
noncomputable def c261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4110767863137) c261tlrl c261tlrr
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4211906938592725) c261tll c261tlr
noncomputable def c261trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xed6bd1cdb17aa076bd1cdb17aa002bd1cdb17aa056bd1cdb17aaad6bd1cdb17aaef6b5000717aa000151cdb17aa076b5000717aaad6b5000717aaed6b5000717aaaf6b5000717aa0001d1cdb17aa
noncomputable def c261trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xaf6aa000734b6ef6aa000734b6ef7bd1cdb17aa056aa000734b6076aa000734b6ed7bd1cdb17aa077bd1cdb17aa057bd1cdb17aaef6bd1cdb17aa003bd1cdb17aaad7bd1cdb17aaaf7bd1cdb17aa
noncomputable def c261trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3086041860478890) c261trlll c261trllr
noncomputable def c261trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x56b500016abfad6b500016abfaf7aa00e6d8eeef7aa00e6d8ee0000000016abfad7aa00e6d8eeed7aa00e6d8ee003aa00e6d8eeed6aa000038ce002aa00e6d8ee057aa00e6d8ee077aa00e6d8ee
noncomputable def c261trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56bd1cdb6abfad6bd1cdb6abf000151cdb6abf0001d1cdb6abf002bd1cdb6abf076b500076abfaf6b500076abf056b500076abfad6b500076abfed6b500076abfef6b500076abf
noncomputable def c261trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4176722551466687) c261trlrl c261trlrr
noncomputable def c261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050775399905486) c261trll c261trlr
noncomputable def c261trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2b500e76abf003b500e76abf077bd1cdb6abfaf7bd1cdb6abfef7bd1cdb6abf057bd1cdb6abfad7bd1cdb6abfef6bd1cdb6abf076bd1cdb6abfaf6bd1cdb6abf003bd1cdb6abfed7bd1cdb6abf
noncomputable def c261trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xad6b59b778ed7ed6b59b778ed7000159b778ed7002b59b778ed7056b59b778ed7ef7b500e76abf000009b776abf077b500e76abfad7b500e76abfed7b500e76abfaf7b500e76abf000009b778ed7
noncomputable def c261trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 96434915863231) c261trrll c261trrlr
noncomputable def c261trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2bd9b778ed7056bd9b778ed7af7b59b778ed7ef7b59b778ed70001d9b778ed7ad7b59b778ed7ed7b59b778ed7003b59b778ed7af6b59b778ed7ef6b59b778ed7057b59b778ed7077b59b778ed7
noncomputable def c261trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xaf7bd9b778ed7ef7bd9b778ed7ad7bd9b778ed7ed7bd9b778ed7077bd9b778ed7ef6bd9b778ed7003bd9b778ed7ed6bd9b778ed7076bd9b778ed7af6bd9b778ed7057bd9b778ed7
noncomputable def c261trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3050859612573399) c261trrrl c261trrrr
noncomputable def c261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 130522369461975) c261trrl c261trrr
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4176757395253951) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 95335389534122) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1cdbb0007300e6d0000300000), (unpackWindows 33 4 5 0xef7bdaf7bd077bded7bdad7bd057bd003bdef6bdaf6bd076bded6bdad6bd056bd002bd0001def7b5af7b5077b5ed7b5ad7b5057b5003b5ef6b5af6b5076b5ed6b5ad6b5056b5002b500015ad6aa002aa00000), c261t⟩
theorem c261tllll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tllll.values = true := by
  decide +kernel
theorem c261tlllr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlllr.values = true := by
  decide +kernel
theorem c261tlll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 95335389542056) c261tllll c261tlllr (by decide +kernel) c261tllll_closed c261tlllr_closed
theorem c261tllrl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tllrl.values = true := by
  decide +kernel
theorem c261tllrr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tllrr.values = true := by
  decide +kernel
theorem c261tllr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3087107012410452) c261tllrl c261tllrr (by decide +kernel) c261tllrl_closed c261tllrr_closed
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 90678475860) c261tlll c261tllr (by decide +kernel) c261tlll_closed c261tllr_closed
theorem c261tlrll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlrll.values = true := by
  decide +kernel
theorem c261tlrlr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlrlr.values = true := by
  decide +kernel
theorem c261tlrl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 95335389541721) c261tlrll c261tlrlr (by decide +kernel) c261tlrll_closed c261tlrlr_closed
theorem c261tlrrl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlrrl.values = true := by
  decide +kernel
theorem c261tlrrr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlrrr.values = true := by
  decide +kernel
theorem c261tlrr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2608240530) c261tlrrl c261tlrrr (by decide +kernel) c261tlrrl_closed c261tlrrr_closed
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4110767863137) c261tlrl c261tlrr (by decide +kernel) c261tlrl_closed c261tlrr_closed
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4211906938592725) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trlll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trlll.values = true := by
  decide +kernel
theorem c261trllr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trllr.values = true := by
  decide +kernel
theorem c261trll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3086041860478890) c261trlll c261trllr (by decide +kernel) c261trlll_closed c261trllr_closed
theorem c261trlrl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trlrl.values = true := by
  decide +kernel
theorem c261trlrr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trlrr.values = true := by
  decide +kernel
theorem c261trlr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4176722551466687) c261trlrl c261trlrr (by decide +kernel) c261trlrl_closed c261trlrr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050775399905486) c261trll c261trlr (by decide +kernel) c261trll_closed c261trlr_closed
theorem c261trrll_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trrll.values = true := by
  decide +kernel
theorem c261trrlr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trrlr.values = true := by
  decide +kernel
theorem c261trrl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 96434915863231) c261trrll c261trrlr (by decide +kernel) c261trrll_closed c261trrlr_closed
theorem c261trrrl_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trrrl.values = true := by
  decide +kernel
theorem c261trrrr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trrrr.values = true := by
  decide +kernel
theorem c261trrr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3050859612573399) c261trrrl c261trrrr (by decide +kernel) c261trrrl_closed c261trrrr_closed
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 130522369461975) c261trrl c261trrr (by decide +kernel) c261trrl_closed c261trrr_closed
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 3) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4176757395253951) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 3) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 95335389534122) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 16699433397
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30cbc0c00c3c3030300c1
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33cbcf200f8c3f
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 16699513397
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c00c3c303030ccc
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbc3233f7cfd30c80f2
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c263tll c263tlr
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcf3ff0fc33ffcfc03f3ffbffef3fbff200f8cfe0ff8c3f
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 24827361397
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e030c0c100c0c0c0c040f2
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1339433437
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3f00c10f04c3cf0f00f000c3c30c3c0cfc
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c0fec3f830f3fcbff2f3340f20fc803e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2619433437
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f200f80c100c3c3030f0ccd
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 3899433437
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f200f80c100c3c3030f0ccd
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 7739433437
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf830f03c8ccd3f3403e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 15419433437
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cc1f307c3c00c3c3030f00c1
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc03e03c8cf2f3cb03e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 16699433437
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f00f8cf2f3c833ff3340c13334c3c00c3c30f0f00f2
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 20539433437
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0ff833e03f833f0fcbfcd03cbccd0f04ccd3f3403e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 21819433437
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf833f03c8ccd3f3403e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 23099433437
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf833f03c8ccd3f3403e3cf3ff030f3f3000c3c30f3c00c1
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1339513437
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f40f200f80fc00c3c3030f00c1
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 3899513437
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00c133f7c3c00c3c3030f0cfc
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfc3f83cf3f3c03e0fc8ff2ffc80fe
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 7739513437
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf00f833e3ff40c133f40f230f3cf0ffc033000c3c30fcc0f3c
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 14139513437
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff00fbcfd03c83ff0304cfcf3f0c3c00c3c30f0f0cfd
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15419513437
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f200f80c100c3c3030f0cfd
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 16699513437
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0fc803e33f8ffe
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 20539513437
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3fe0ffcfff0fc803e33f7cfd03c80fe
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 21819513437
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ea35b62b2b1b8d6d8ac03ea000e2b2b1b80038acbc6e000e2b1f58800038c8de20000e32f13800018000000000602b13800018003ea00006000078000aa4
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3201000035cc806378adabbb4001e01aeb90007adabae47d6201aeed2378806bbb403ead5b62b2b1bb56d8acbc6ed5b62b1f58adabbb4
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237211461804) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2000048e00000025e4a3788d6d5dd7d62d5b5776378b56d5dd001e35b5754007b56d5d57d62000d676378800359d001e000d755f588d6d5dd
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b1badab6c7bc6eb6adb1eb1b806b6c7bc6e01adb1c0faadab6c7000001ae6fc0002dab9bf0000d5e5e48002006bcce0008b6af3380fa806b6c7
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14129042) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56046081) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x178deb1b81f58de2fac40078000), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237211461804) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14129042) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56046081) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 23099513437
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe03c83f200f8ffe
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 187433457
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0c03e03cb0f20c0f0cdc3040cdf00403030c0c3c0307032
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 251433457
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0c03e03cb0f20c0f0cdc3040cdf00403030c0c3c0307032
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 443433457
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf303f03c8003ef00c800c1f033400f23c0043c3ccf0f0303c000c33030cc0f0f301
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 827433457
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c13307cc1f0f3c0100c0c3030f00c1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3c803e03cb0f233cb03e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 891433457
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10337c3c00c0c3030f3c01
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfcf203cb0f233c803e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 10299473457
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307c3c00c0c3030f3c01
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ec0f8cf2c0c80f2c3cbcf2
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 187513457
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0c03e03cb0f20f0f0fdc3040fdf00403030c0c3c0307032
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1339433477
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f33f030f30f000c3c3003c03f0
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337fc133343c13ff3ffc0304fc1
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fbc3e03fbff203c83f23fc803e
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffef3f83fecffbffe
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 2619433477
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f00f80f2c3c830ff3370c13334c3c00c3c300307c32
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 3899433477
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f00f80f2c3c830ff3370c13334c3c00c3c300307c32
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 7739433477
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f37ffc33f3cfc3ff00c1
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fcbff200f80f2f0c8f32fccbcf2
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3c3fefcf8cfef3f8ffe
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 10299433477
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000c1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f003c8003e030f8fc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 15419433477
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc13337c3c00c3c3030f00c1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc03e03c8cf2f3cb03e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 16699433477
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3c80f233c803ef3340c13334c3c00c3c30f0f3c32
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 20539433477
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdfff00c133f3cfc3ff03c1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3ef0f833e0fcbff2fcc80f2f3c803e
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe03f8cfef3f8ffe
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 23099433477
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340c1f3f0ffcfff0ccd
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e00fbc3e0cf83f2fcc80f2f3cbff2
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe33fbcfe0ffbffe
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 1339513477
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff00fc00c3c3030f30fc
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbc3203c8cfdfff00c1c307cfd
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3f803ecfc8ff2ffc8c3e
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fffe0ffb3fe3ff83cf
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3899513477
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8ff2f0c8cfdf3f40f2fff3cfc3ff0c3c00c3c3033f00c1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fffecff8ffe0f3ccfef3f80fe00fbc3ec3f83fe
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 7739513477
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7ffc33f3cfc3ff00c1
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fcbff200fbcf2fcc80f233c83f2
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3c3fefcf8cfef3f8ffe
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 10299513477
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc0fff03cfcff3f033fc0fcf030fc000c3f0300c0f3f0fc
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff2000f803f23cfc80ff23c0c800f200304f0fdfc3f40cf2
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfe3f3f8f0fefc3f80cfe3fcfbff3efc0f80f3e0fcf830fe
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3cfffeffff833cffcff80ffe00ff833fe3cff83ffe
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 14139513477
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cbffc0304cfd33f3cfc00c3c3030f0ffc
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc803ef0f83fe
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15419513477
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03c803e0ffccfdf3f4c3c00c3c300307c32
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 16699513477
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cfdf3f7c3233f0ffc00c3c3030f00c1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe00fbc3e33f8ffe
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 20539513477
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0c83c1fff00c133f4cfc0ff03f000c3c3030f0ffc
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3fbc3e0fc803e03f83fe
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 23099513477
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cfdf3f7c3233f0ffc00c3c3030f00c1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe00fbc3e33f8ffe
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part123
