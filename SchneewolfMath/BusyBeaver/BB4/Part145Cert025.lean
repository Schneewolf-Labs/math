import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2280M : Machine 4 := unpackMachine4 510708477
noncomputable def c2280tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xf3d694000d41e645a57a500000078d001d694d41b55e3400000741b5635930000014000000a0c0000000000000c00014a1c0000003007a57870000000c00000014d41b56320
noncomputable def c2280tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3cf3cf41b75059b001cf3d06dd4166c1cf3cf41b75059b073cf3cd4194166c95e94f00000359b000001db54d4166c0073cf35065059b0f3cf3cd4194166c
noncomputable def c2280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 92084098881132) c2280tlll c2280tllr
noncomputable def c2280tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x14000d41b3d00014a0000036c7657a57800000db1d0000006d53506c7400000106d5205013cf5a500d41b79d073d69403506de84000000000003140400000106d58d315
noncomputable def c2280tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x14a0000001c08f3cf5906dd41b950001d641b8506e5401cf5906dd41b950073d63506506e5473cf58d41941b953cf3d63506506e5473cf5906dd41b95
noncomputable def c2280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1627463301465381693) c2280tlrl c2280tlrr
noncomputable def c2280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127339037202028) c2280tll c2280tlr
noncomputable def c2280trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x73cf580350665420000050000db3ca8f5a5780000365420001d641b54d9509e94f58000000d0e0000006d58d31c0800000153506c7020053d6000000343800000003506d516
noncomputable def c2280trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3cf3cf41941b3d6801cf3d06506cf5a1cf3cf41941b3d6875a57803506e1561cf3d63506dd9508f3cf58d41b765420073d63506e1950800073d06506cf5a
noncomputable def c2280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1098022340165788994) c2280trll c2280trlr
noncomputable def c2280trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3d695e00d41b7659695e9400036cf7a0001d63506d5363800001db8506cf5a0073cf6dd41b3d6873cf3db7506cf5a3cf3cf6dd41b3d68f5a578000d4196e
noncomputable def c2280trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75a53506e141ec73d694d41b7507b3cf5a53506dd41ec73d69403506507b00014f00000d416e57a53c00003505b00000741b54d416cf3d69403506507b
noncomputable def c2280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 56936974339) c2280trrl c2280trrr
noncomputable def c2280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127386398412634) c2280trl c2280trr
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2700567133829465858) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x41b5633506e13506dd00d41b00d4193506d541b85041b7503506506d535000035041b54d00000d000003000000), (unpackWindows 20 4 6 0x5a57a53cf5a51cf5a50075a595e95e3d695e3cf3d61cf3d60073d60001d695e94f3cf3cf1cf3cf0073cf0001cf00014f00014a000007000005000000), c2280t⟩
theorem c2280tlll_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tlll.values = true := by
  decide +kernel
theorem c2280tllr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tllr.values = true := by
  decide +kernel
theorem c2280tll_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 92084098881132) c2280tlll c2280tllr (by decide +kernel) c2280tlll_closed c2280tllr_closed
theorem c2280tlrl_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tlrl.values = true := by
  decide +kernel
theorem c2280tlrr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tlrr.values = true := by
  decide +kernel
theorem c2280tlr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1627463301465381693) c2280tlrl c2280tlrr (by decide +kernel) c2280tlrl_closed c2280tlrr_closed
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127339037202028) c2280tll c2280tlr (by decide +kernel) c2280tll_closed c2280tlr_closed
theorem c2280trll_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280trll.values = true := by
  decide +kernel
theorem c2280trlr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280trlr.values = true := by
  decide +kernel
theorem c2280trl_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1098022340165788994) c2280trll c2280trlr (by decide +kernel) c2280trll_closed c2280trlr_closed
theorem c2280trrl_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280trrl.values = true := by
  decide +kernel
theorem c2280trrr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280trrr.values = true := by
  decide +kernel
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 56936974339) c2280trrl c2280trrr (by decide +kernel) c2280trrl_closed c2280trrr_closed
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127386398412634) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 3) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2700567133829465858) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 766708477
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c7c0c00c0c303030ccc
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03e33ccff2c0c83f2cfcbff2
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 1086708477
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f40fcc0ff3000f10c030f0cc000c3303003fc033cc
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccffe3c3cc33f300ff8c3fe0cfcbc03e303f80ffe
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 1150708477
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd03ff400f103fc4c0fd3c33033cc000c330300c0303fcc
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccffe3c3cc33f3303f8c3fe0cfc80ff2f00f80ffe
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 2) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 69116477
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3003b0fdc0c83c3c3c70cc03c4c0c00c0c3003300fd
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 72316477
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0c80fdc3f400e03c70cc00c4c0c00c0c3003330f1
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 75516477
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0cb0fd00c800ec3c70cc03c4c0c00c0c3003300fd
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 78716477
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3003b0fdc0c8003c3c70cc03c4c0c00c0c3003300fd
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 85116477
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f103330cc03c4c0c00c303030c3c0c
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f032f3c40fdc3f400e
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 88316477
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f03203f70fd00380f100c7031033003030c0c0cc3330f1
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 91516477
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0cb0fd00c800ec3c70cc03c4c0c00c0c3003300fd
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 94716477
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c003c0c800ec00c0fd03c70f1033003030c0c0cc3330fd
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 101116477
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc300fb0fdc0c83c3c3c70cc03c4c0c00c0c3003300fd
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 110716477
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c70cc03c70f13033c0c00c303030c00cc
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c03e03f70fdc0c8c03
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 120316477
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc300fb0fdc0c83c3c3c70cc03c4c0c00c0c3003300fd
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 123516477
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0f2c0c80f200f80fd03c70f1033003030c0c0cc3330fd
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 126716477
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3300f1c3c4c0c00c0c3000300cc
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c300cb03200fb0c3
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 129916477
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0fdc0c83c303c70f100c0c3030300fd
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 197116477
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c30338032c0cb0ce03f40f1c3c400c00c0c3030330fd
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 200316477
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c300380cec33b0c3
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 203516477
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3033b032003b0cec3f70f103f4c0c00c0c3003c4032
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 213116477
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0fd0cc33330c003c733300c0300330000c330300ccc3300c
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3ccf0c0cce3333803c3333c800ce333f4c032303c8c0ce
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 222716477
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203f70fdc0c80f100c0c3030330f1
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f303033b0ce0c0cf03
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 229116477
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0fec0c80fe0f0f0f103f4c0c00c0c3003c70fd
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 245116477
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc433cc0ff3000f103fc03ff0000c330300cfc0300c
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc303ff8cffe0cf0c03fe03ff4c032303f8c3fe
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 248316477
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c4cccf330c0c00c0c30f0300f1
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3c0cb03effc40fdc3f40fe
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 251516477
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf2c3c40fdc3f4cccf330c0c00c0c30f0300f1
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3ffcb03e0fcb3f23fc80fe
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 254716477
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0fec0c80fe0f0f0f103f4c0c00c0c3003c70fd
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 1537916477
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0c032c0cb3c303f40f1c3c400c00c0c3030330fd
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2817916477
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033f3c3030f0c30f0cfc3
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 7937916477
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0fd0cc33330c003c733300c0300330000c330300ccc3300c
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f33c30033cc0cf333c803c3333f4c032303c833c3
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 10497916477
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f43fd03c70f103f4ff0ffc0cf000c0c30f3c0c0c
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33cf320f0c3323ff7032cccb3c3
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 14337916477
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c3c0c83c33f0f0f103f4c0c00c0c3003c70fd
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 15617916477
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0320f0cfc303f70f130f4c0c00c0c3003c70fd
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 389116477
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc03c330f0c33c30300c000c30030cc0c3300c
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3c0fc8c00e0cf0cc032c03c4c0f1303f403f2
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 392316477
noncomputable def c2315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8e8e786d0043a39e1b428adcf0da4c0000dbba0528ad8003a4ca2b639e1b40002800040c000adbb9030a838000180000000006028a280001800000dbb86000000eee814
noncomputable def c2315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x540003b9ddd1401cf78774500039950000000ca040005dc3281ed14000e65410ecf0da5cdd140000a0410e8003a5c2a3ad9e1b4010eb6786d02a3b3c36973b450000281
noncomputable def c2315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2795409737424) c2315tll c2315tlr
noncomputable def c2315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21da0e7853656e8d9e14d95ba0e7853656e8000143a1da000050e476839e14d80544f0dbf500213c36fd77454f0d9eddd1586cf787b4561b3de1ed153c367b40540000382
noncomputable def c2315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21da61b3c2b000186ddd0d5ba61b3c2b476801cf0ae1da0073c2b476986cf0ac0028077723000b86ddc8c05461b7eba8768d9e14d80080077eba002186dfae95ba0073c2b
noncomputable def c2315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1226807149878) c2315trl c2315trr
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4072971648481) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b3c0e78c36e01df0d980736ddd3c340018000), (unpackWindows 12 3 5 0x43a54768adc3b44768add0008768add1402a00028000), c2315t⟩
theorem c2315tll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tll.values = true := by
  decide +kernel
theorem c2315tlr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlr.values = true := by
  decide +kernel
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2795409737424) c2315tll c2315tlr (by decide +kernel) c2315tll_closed c2315tlr_closed
theorem c2315trl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trl.values = true := by
  decide +kernel
theorem c2315trr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trr.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1226807149878) c2315trl c2315trr (by decide +kernel) c2315trl_closed c2315trr_closed
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4072971648481) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 395516477
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4323ad9b20a8cb6b66c80000daba050a8c8eb66c892b23ad9b20002800040c000adab90324a3800018000000000600a8380001800000dab86000000eae814
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1515b36b9732556cdae50001570ca040540003a9dcc94000ea764acd6cd95404335b3655010c80039540432dad9b224ac80039542a335b365500000003281
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520263648968) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2001d72e805459b5cba4664dad94d959936b65368664dad94d91990eb653656643ad94d9599000050e01500000e0b32500003828664000143a1990eb6536
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x219959b5b2b000166d5d0e1990075b2b466566d6cad59959b5b2b000b66d5c8d1990075b2bcc9401d736b32559b5cda000a01d5c8d5990075b2b
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2241551546) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2238503653) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6d6c3adacda80756d5d5b340018000), (unpackWindows 11 3 5 0x8664ac95198664acc91990010cc9402a00028000), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520263648968) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2241551546) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2238503653) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 398716477
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c3c033f00c03c333030000c0c030f00c0300c
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cccc330ff0cf3c303f0ccfc33ff0c
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2f03f4c032f00cbf0f10c3c730f13c3c4c0fd
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0f33c33cf0f000330fcbc3f23003833c3
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 405116477
noncomputable def c2318tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b814a6c800003aba05000036ae814042e0029b20002800040c00000000600a8380001800000dab8600002b6ae40c
noncomputable def c2318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04a8ba94d954042ea536550a8b814d9542a2ea529b2010ba94a6c8042e000e55010b814d954
noncomputable def c2318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71807837896) c2318tll c2318tlr
noncomputable def c2318trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1179014a53685e40001439179000a53685e400294d8008294dadd0150000ea74008014dadd0150a536b740540000382
noncomputable def c2318trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6d5d0c0028075723000aa6d5c8c05429b5bba45e4a5294da179294a536002001d6ee800829b5bba
noncomputable def c2318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300224775478) c2318trl c2318trr
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89928321) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x14da80756d5ca5340a6a94a029400280018000), (unpackWindows 6 3 5 0x10b9517002002a00028000), c2318t⟩
theorem c2318tll_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tll.values = true := by
  decide +kernel
theorem c2318tlr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tlr.values = true := by
  decide +kernel
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71807837896) c2318tll c2318tlr (by decide +kernel) c2318tll_closed c2318tlr_closed
theorem c2318trl_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trl.values = true := by
  decide +kernel
theorem c2318trr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318trr.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300224775478) c2318trl c2318trr (by decide +kernel) c2318trl_closed c2318trr_closed
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89928321) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 414716477
noncomputable def c2319tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x158ff770eb0000bddc14f0002f7707a8563e0003ac258f8000eb0000a0001430002bea850c00000000600aa380001800000faa06000000f70914
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6e0f2810001b83ea540554190c7c0000000ca0400055032812abfb876db00550190c7c2abfb83ed5012f8003b6c2abe0076db00090190c7c
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 125241288) c2319tll c2319tlr
noncomputable def c2319trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaac6e0cfc2002401eff095fb777063e2ab00033f0812c000cfc201540000e0a5fb000060e2ab000777f412c001ddfd2ab1b8777f405541f5fa2
noncomputable def c2319trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x903bb86301550eee18c12f800c85b2abfb83216c05503bb863000107d500c002807b82b01550eeff095fb000067657edddc19d8aaf800c85b
noncomputable def c2319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22820929474) c2319trl c2319trr
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817029533) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6e1d003b0eec1dd807b83ebddc3707ee0c0018faa00018000), (unpackWindows 8 3 5 0x4be557c12c1558002402a80028000), c2319t⟩
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tll.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlr.values = true := by
  decide +kernel
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 125241288) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319trl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trl.values = true := by
  decide +kernel
theorem c2319trr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trr.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22820929474) c2319trl c2319trr (by decide +kernel) c2319trl_closed c2319trr_closed
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817029533) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 421116477
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03e0cf0cc0fd300c803f203c3030cc000c330300c03000f1
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 430716477
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x56e8fbf30d25ba0efcc34c6e83bf30d31ba0008c3456e800230d25ba0008c3456e83bf30d00000ef0914000a3bc1430002bef050c0000fbc060000000001802a8e000060298d8000180000a00014300003ef0914
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154000ee7400000032810001780ca0412dde0fa5ca636000e970aadde0fa5ca637783e970aad8003a5c04b6fbc1f4298dbef07d0a6363bc1f431ba3efcc342ab63bc1f4012d8ef07d02ab6fbc1f4012d8003a5c
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2592615681076) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2401df70b1ba3ef06be015401df7095ba3ef06be96e83bc1afb1ba0ef06be96e8fbc1afb74c0000da296e80001a3b1ba000068e01540000e080555e0fbed0025783efb774c5e0fbed56e80001a395ba0ef06be
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x31ba41f786356e907de18e5ba41f786396e801de18c00041f784b56e801de18f1ba0077863dd1a01df90c002807782b000b07de0af74c41f7df2002507df70b74c0077df2dd1a000100f746c1f7e43
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22886186434) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799972330477) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x107dc03bbef01de1783c0018000), (unpackWindows 11 3 5 0x14c6c12d955bdd318dd25ba2b74002402a80028000), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2592615681076) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22886186434) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799972330477) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 437116477
noncomputable def c2322tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b816b6c800003aba05000036ae814042e002db20002800040c00000000600a8380001800000dab8600002b6ae40c
noncomputable def c2322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04a8bad6d954042eb5b6550a8b816d9542a2eb5adb2010bad6b6c8042e000e55010b816d954
noncomputable def c2322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71807973064) c2322tll c2322tlr
noncomputable def c2322trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1179016b5b685e40001639179000b5b685e4002d6d80082d6dadd0150000ea74008016dadd0150b5b6b740540000382
noncomputable def c2322trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb6d5d0c0028075723000ab6d5c8c0542db5bba45e4b5ad6da1792d6b5b6002001d6ee80082db5bba
noncomputable def c2322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300224910774) c2322trl c2322trr
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89928321) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16da80756d5cb5b40b6ad6b02d6002c0018000), (unpackWindows 6 3 5 0x10b9517002002a00028000), c2322t⟩
theorem c2322tll_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tll.values = true := by
  decide +kernel
theorem c2322tlr_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tlr.values = true := by
  decide +kernel
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71807973064) c2322tll c2322tlr (by decide +kernel) c2322tll_closed c2322tlr_closed
theorem c2322trl_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322trl.values = true := by
  decide +kernel
theorem c2322trr_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322trr.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300224910774) c2322trl c2322trr (by decide +kernel) c2322trl_closed c2322trr_closed
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89928321) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 440316477
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cc003c73f0cf3c303f0c0c3300f0cc3c30300c000c330303c030cf0c
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c33cf0cc03ec0fc8c3f20cf0cc032f00c8c0fd0c3c730f1f03f403f2
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 443516477
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cc003c73f0cf3c303f0c0c3300f0cc3c30300c000c330303c030cf0c
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c33cf0cc03ec0fc8c3f20cf0c30f2cc3c8c032303f7c0fdf00c803f2
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 446716477
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c33c300fc8c032003c8c03e003c40f0c0c330300c000c3303000c30c0fd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 449916477
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf310ffc0300c00cc43cf0000c330300c3c033f0
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc30cf0c0ffd03cf4c0fd00ff4c032
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 517116477
noncomputable def c2327tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x646f1ba8722b1bc6ea00060071ba8722a01c6ea268a8071ba8000a0001031c87000040c00000000600a838000180720e0000602687000040c
noncomputable def c2327tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe379b1000178de6c400000032810150000e2750e4000389d721d1bc517268746f145c721c01c5172687007145c002601c5170009c6f145c
noncomputable def c2327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648592817064) c2327tll c2327tlr
noncomputable def c2327trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1345e2aaba4390000dd190e40e2aaba04d038aaae90e45e2aaba01500000e090e4000038204d038de3550e45e378d504d178de3540000e2a616
noncomputable def c2327trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x268746f152300271bc548dc8700715239a1c01c548dc8746f152304d178ddd180005e2a64e439038ddd181340e37746439178ddd180028071523
noncomputable def c2327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82678134598) c2327trl c2327trr
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160729819349) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 8 3 5 0x273439c870268439002a00028000), c2327t⟩
theorem c2327tll_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tll.values = true := by
  decide +kernel
theorem c2327tlr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tlr.values = true := by
  decide +kernel
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648592817064) c2327tll c2327tlr (by decide +kernel) c2327tll_closed c2327tlr_closed
theorem c2327trl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trl.values = true := by
  decide +kernel
theorem c2327trr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327trr.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82678134598) c2327trl c2327trr (by decide +kernel) c2327trl_closed c2327trr_closed
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160729819349) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 526716477
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c0fc303c38c03203cc803c3303f4300c003c433f0000c330300ffc00ffd
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 533116477
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cccfc33ff00c0333c30000c33030030c33f30
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc333cc80f0e0cf0cc032303f4ccfd33ff4cc32
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 536316477
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4300c030c433f0000c330300fcc03ff0
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03c30cf0c0f32033f40ffd300c80f0e
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 539516477
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f4300c003c433f0000c330300fcc03ff0
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03c30cf0c0f3203ff4c032030c80f0e
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 2) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 542716477
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c400fd0c0303ff0cffc03c0c0cfc33c30cfcc33030000c030300f0c333f0
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c3fc300f0c0f0e0300c33c303cc8c032330c8cffd333f40ffd000c8cf32
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 549116477
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c303f0c0f3203ff4c03203cf8300c003c433f0000c330300ffc0c0fd
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 558716477
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc03203cf800f1000c330300c030c0fd
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 565116477
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc003c43ff00c03030cc033c03cf0000c330300c3c033f0
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0f3e33cf833c3300c80f32303f403fd03ff4c03e
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 568316477
noncomputable def c2336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2db75746550002c6aeb442db6000e551b6d8003954000a0001032db68000b2c00000000600a8380001806d8e00006000028eaeb44
noncomputable def c2336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6db75765b24b6d800b6c96db6002db24b6dd5d96c900015744a040540003a9db6da3abad92db6c6aeb640000000ca076db0003a9d
noncomputable def c2336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1884909541716) c2336tll c2336tlr
noncomputable def c2336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6db71aba2d8b6d8eae8b66db63aba2d8b6dc6ae8b6b6e400016380000eae896db6d5746bb40540000382db6c0000e0800046ae896
noncomputable def c2336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2db6ba3575b000a01d5c8edb6807575b000ae8d5d6edb90eaecc6db6c01d76e805b3a35dbadb6ce8d76eadb946aecc6
noncomputable def c2336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24428109242) c2336trl c2336trr
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24517614317) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe8d403ad5d18d5c3ab80018000), (unpackWindows 8 3 5 0x6db65b6f6db00b6b6da02a00028000), c2336t⟩
theorem c2336tll_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tll.values = true := by
  decide +kernel
theorem c2336tlr_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tlr.values = true := by
  decide +kernel
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1884909541716) c2336tll c2336tlr (by decide +kernel) c2336tll_closed c2336tlr_closed
theorem c2336trl_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336trl.values = true := by
  decide +kernel
theorem c2336trr_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336trr.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24428109242) c2336trl c2336trr (by decide +kernel) c2336trl_closed c2336trr_closed
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24517614317) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 571516477
noncomputable def c2337tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc3c330ff0cffc3030cc3c033f00c000c330300c0303f0c
noncomputable def c2337tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff30f3ccfcf303fccff33033cc0f3333ccc3f33333cc
noncomputable def c2337tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c2337tlll c2337tllr
noncomputable def c2337tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c830f2cc3c8f0f2f03f4c032fff3000f1303f7c032
noncomputable def c2337tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbc3f20cfcb33f2ff3c803f20f3cb3cf23f3c8c3f2
noncomputable def c2337tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2337tlrl c2337tlrr
noncomputable def c2337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2337tll c2337tlr
noncomputable def c2337trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfbfff2300fbc03e0ffcb3ff203fc8cff2f3fc8fff2
noncomputable def c2337trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fbc0fe033f8ccfe3fcfbff3ef3cf83f3ecfcf8c0fe
noncomputable def c2337trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c2337trll c2337trlr
noncomputable def c2337trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff833feccff8f3fe00ff8c3fecf3f8fcfeff3fbc3fe
noncomputable def c2337trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0c33c3ccf0cf3c3cfff8fffe33ffbcffe0fffbfffe
noncomputable def c2337trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2337trrl c2337trrr
noncomputable def c2337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2337trl c2337trr
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c2337t⟩
theorem c2337tlll_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tlll.values = true := by
  decide +kernel
theorem c2337tllr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tllr.values = true := by
  decide +kernel
theorem c2337tll_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c2337tlll c2337tllr (by decide +kernel) c2337tlll_closed c2337tllr_closed
theorem c2337tlrl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tlrl.values = true := by
  decide +kernel
theorem c2337tlrr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tlrr.values = true := by
  decide +kernel
theorem c2337tlr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2337tlrl c2337tlrr (by decide +kernel) c2337tlrl_closed c2337tlrr_closed
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2337tll c2337tlr (by decide +kernel) c2337tll_closed c2337tlr_closed
theorem c2337trll_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trll.values = true := by
  decide +kernel
theorem c2337trlr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trlr.values = true := by
  decide +kernel
theorem c2337trl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c2337trll c2337trlr (by decide +kernel) c2337trll_closed c2337trlr_closed
theorem c2337trrl_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trrl.values = true := by
  decide +kernel
theorem c2337trrr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trrr.values = true := by
  decide +kernel
theorem c2337trr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2337trrl c2337trrr (by decide +kernel) c2337trrl_closed c2337trrr_closed
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2337trl c2337trr (by decide +kernel) c2337trl_closed c2337trr_closed
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 2) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 574716477
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd0ffc0300c003c43cf0000c330300c3c033f0
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0cc30cf0c0f3203ff4c03200cc80f3e
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 8257916477
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cccfc33ff00c0333c30000c33030030c33f30
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f33cc833c30ff0cc032303f4ccfd33ff4cc32
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 10817916477
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40cfd0c0303c0c003c73f30ccfc33c30000c330300fcc33ff0
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f0f03c0c03c30cf0ccf320000c0c3233ff4c032330c80c03
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
