import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c157M : Machine 4 := unpackMachine4 23085252477
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fecc0fcc002003f700fd303fb3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 77260477
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 141260477
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 205260477
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c03b0fd3fc7ff103f4002
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 269260477
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 397260477
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f13033c0c00c303030c0ccc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fdc00b00e3fc7ff1f3c43f1cfc40fd
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 461260477
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 525260477
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c03b0fd3fc7ff103f4002
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 717260477
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0380fdcfc4ff1ffc70fd
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 845260477
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c02c0380fdcfc4ff1ffc70fd
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 909260477
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c03803330cf0fd3fc7ff103f7002
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1037260477
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c03bff10fc73f13fc40fd
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1101260477
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0380fdcfc4ff1ffc70fd
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1165260477
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303030031
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33030b0c2c03b0fdffc403d03f7002
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 285260477
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303030031
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300f002ffc40fdc3f700e
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 541260477
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd274b6840003b31b99000cc74b684aa300038952a8c0000a040000003281015401c6e6406db98ecc8002f276691006d818ecc82aae000e9100000000180518a0000600002800050c002ec76691006dba4ecc8
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2f2731d4caab800c753002ec731d4c00049d240305e8e93999800031d2403000ac749cac17a018e6660154063a578000398e95e55e8000183800349d98ed01540000c080003a483020000e93a45817a398e666
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 857577709) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93b2c7664e931d2749ce6380c749cc639800300018000), (unpackWindows 7 3 5 0x555c00b80aa2a8c00180028000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 857577709) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 925260477
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e30cf0fd3fc7ff103f7002
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1181260477
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa30000281bd300000a0400bc9f2a6c002ec7ca9b2f4bb1f2a6cbd2f27ca9b0aab8003a44bd2e000e9129828000180000000006014628000180000a0001432f4b800ca6c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5e801c6f8417a019bbe1bd30c7cb6f6f4c49f2dbd05e801c6f8400331f2da5000d27cb6940550071b992a8c000e256f4c00038950000f96ee66f4c000cdbd
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x297a3e4fc4a0154063e57a97a018fc4aa5e800030c817a018fc4a05e8f93f12957a000060ea5e80001838055000030205e8f96ef8697a3e5bbe10000f924c080003e4f916
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2f27c9f4ef4bc9f27d3bd2e0031f4c00bb1f27d3bd2ec7c9f4c00049f2483000ac7c9eac17a3e4f95ea5e8063e5780003e4f95ea5e8f93e578aab800c7d3
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101470239070) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2850249358305) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127c98f93e4f031e00300018000), (unpackWindows 10 3 5 0x2f4c5e972aae005e97a02f4015455180028000), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101470239070) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2850249358305) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 109260477
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f13033c0c00c303030c0ccc
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fdc00b03e3fc7ff1f3c43f1cfc40fd
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 173260477
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f002c0f80fdcfc4ff1ffc70fd
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 237260477
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f002c0f80fdcfc4ff1ffc70fd
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 301260477
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0f8003c00f0fd3fc7ff103f7002
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 429260477
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c030c0c00c0c300030ccc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03000b002c0f80fdcfc4ff1ffc70fd
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 493260477
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f030ccc00c0c303033ccc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0fdc00b03e00f703dcfc4ff1ffc40fd
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 557260477
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0fb0fd3fc7ff103f7002
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 877260477
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00bc02c0f80fdcfc4ff1ffc70fd
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 941260477
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ccc00c0c303033ccc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03e30cf0fd3fc7ff103f7002
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1069260477
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f103330cc00c0c303030ccc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00803ec0f80fdcfc4ff1ffc70fd
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1133260477
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf002c0f80fdcfc4ff1ffc70fd
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 573260477
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33030cccc3303ccccc030330c000c030300c033330c
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f403f1c0fc4c3f1033c70cf1003c700f1303c4ccf1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333083302ccc08c0c200c0b0302003f700fd30008c302
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f0cc33330c3cc30c30f30c300cfb033e30cf80cc3
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1213260477
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x365f3da5000cd7cf6940034df3da5015401c6e6400000032812a8c000e2540003e7bb99002f97ce9b000bb5f3a6c002f37ce9b0002800050c0000000060146280001802aae000e910aa30000281
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xbe5f97d3002ed7e5f4c00bcdf97d3000ad7cdeac0004df3483000197cd20caab800d7d3015406be77817a3e6fcce05e8fcbf3380003e6f9960000f9a4c0957a000068e05e806bf3380003f2f9de
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcbf337e5afce5f39be6d7cdf97be6f035e00340018000), (unpackWindows 6 3 5 0xaab8017015455180028000), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 468477
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2c3f70020f080f1c3c4c0c00c0c3000c40fd
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 67676477
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f400e03c70cc00c4c0c00c0c3003330f1
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 70876477
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f400e03c70cc00c4c0c00c0c3003330f1
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 74076477
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f002c3f4002003b0f100c40f1033003030c0c0cc3300fd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 77276477
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c00ec3f7002000f0f100c40f1033003030c0c0cc3300fd
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 83676477
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70cc00c40f13033c0c00c303030c00cc
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f002f3c40fdc3f400e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 86876477
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f00203f70fd00380f100c7031033003030c0c0cc3330f1
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 90076477
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f002c3f4002003b0f100c40f1033003030c0c0cc3300fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 93276477
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c40cc00c0c3030330cc
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c003c3f7002003b003
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 99676477
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f403e03c70cc00c4c0c00c0c3003330f1
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 106076477
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c40cc00c0c3030330cc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0cc0203f70fdc00803e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 109276477
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70cc00c40f13033c0c00c303030c00cc
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3c00803ef3c40fdc3f4c03
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 118876477
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c0080fdc3f403e03c70cc00c4c0c00c0c3003330f1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 122076477
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f403103c70f130300cc00c0c3000330cc
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3c30803e000b00203080c3
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 125276477
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c33003103c4c0c00c0c3000300cc
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0c03ec3f4002c0080c3
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 128476477
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c3f70020f0c0f1c3c4c0c00c0c3000c40fd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 195676477
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0ce000b002c3380fd03c70f1303003030c000c00c70fd
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 198876477
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c300380cec33b0c3
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 202076477
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0cec00800ec33b0fdc3c40fd00c403030c0c0c03c4002
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 211676477
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c430f1cc3c4f0f1c00c400f1ccc30f30cfcc3300f1
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000b003d003f700fdcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0c03c3c0f0cc3c3c0338c0c3f030b000e0033bc0c3
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 218076477
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0ce0c0b3023c0b0ce
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 221276477
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30800203f70fdc0080f1c3c4c0c00c0c3000c403d
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3030f0c30f0c303cc0c003033b0cec00cf03
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 227676477
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3fb00203f83c303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 234076477
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fef008c3e03f83c3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 246876477
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f103c70f133c4cccf330c0c00c0c30f030031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c3f83c3cf0f002c0f80fd3fc7ff1c3f40fe
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 250076477
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe0f0b3c23f0b0fe
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 253276477
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c3fb00203f83c303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1536476477
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cfc3033c3c3000b002cf0c0fd03c70f1303003030c000c00c70fd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 2816476477
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030300f1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033f3c3030f0c30f0cfc3
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 7936476477
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c430f1cc3c4f0f1c00c400f1ccc30f30cfcc3300f1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000b003d003f700fdcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033fc3c3c003c00cf00f0f03c3f0308c0c3f030cc3c3
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 10496476477
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cfc3033c3c30c0b3023c0b3c3
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 14336476477
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0020f0cfc303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 15616476477
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0f0fdc00b3c330f40f1c3c4c0c00c0c3000c40fd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 23296476477
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f403100c0c3030300f1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c30f0b3c23f0b3c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 384476477
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf40ca04002b6326a82a8c0000a040000003281000a0001430002b5e850c0000000060146280001800000d7a06000028df26a8
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5549b1953015526be88800049af403015401be46caaa464d8bd0000f935e54000464d7952aa8f9362f40550000302
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730949760917) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b190df2936326bc037c64d7c9ad7a00018000), (unpackWindows 4 3 5 0x15455180028000), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730949760917) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 8128476477
noncomputable def c223tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33003cc03330cccc0f330c0cc0c330000c0303000cc3c330
noncomputable def c223tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f00f3c030f0cc3c0f0f0cfcc0ff3033cc3cf300fcc3ff30
noncomputable def c223tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200496) c223tllll c223tlllr
noncomputable def c223tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c0303ff0cffc0fff0ccfc0f3f03f3c3fcf00cfc3f3f0
noncomputable def c223tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0cf3c33f30c03c330f0c0cc33330cc0c30c30cf0c30f30c
noncomputable def c223tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c223tllrl c223tllrr
noncomputable def c223tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c223tlll c223tllr
noncomputable def c223tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333313ccc4c331f0cc43331c00c40331cfc30ff0cffc330331
noncomputable def c223tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1033c4ff31ffcc400f1f3cc43f3103cc70f3133cc73f31
noncomputable def c223tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c223tlrll c223tlrlr
noncomputable def c223tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033d30cf4003dc00f4033dcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c223tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3d3fcf4cf3df3cf43f3dfccf40f3d0ccf7333d3ccf70f3d
noncomputable def c223tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c223tlrrl c223tlrrr
noncomputable def c223tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c223tlrl c223tlrr
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c223tll c223tlr
noncomputable def c223trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfd00ff43cfdcf3f4fcfdc33f4ccfd003f700fd033f7ccfd
noncomputable def c223trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffd0fff40ffdc3ff4cffdccff4f3fd30ff7c3fd0cff7f3fd
noncomputable def c223trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c223trlll c223trllr
noncomputable def c223trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc2f330bc0c20330b0cc20030b00c23fff7fffd30008c0c2
noncomputable def c223trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030fcfc20030f00c303f0b0fc2c0f08c3c2f0f08cfc2
noncomputable def c223trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c223trlrl c223trlrr
noncomputable def c223trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c223trll c223trlr
noncomputable def c223trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c3f0f0ffcc300f0f03c30f30f3cc3c330cccc3f330cfcc3
noncomputable def c223trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc3fff0fcfc30ff0f3fc303f0f0fc3ccf0cf3c3fcf0ccfc3
noncomputable def c223trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c223trrll c223trrlr
noncomputable def c223trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cff0f3ffccf00f3f03cf0f33f3ccfc333ccccff333cfccf
noncomputable def c223trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfccf3cf3cffcf3ccfcf
noncomputable def c223trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13263) c223trrrl c223trrrr
noncomputable def c223trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3279) c223trrl c223trrr
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tllll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllll.values = true := by
  decide +kernel
theorem c223tlllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlllr.values = true := by
  decide +kernel
theorem c223tlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200496) c223tllll c223tlllr (by decide +kernel) c223tllll_closed c223tlllr_closed
theorem c223tllrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllrl.values = true := by
  decide +kernel
theorem c223tllrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllrr.values = true := by
  decide +kernel
theorem c223tllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c223tllrl c223tllrr (by decide +kernel) c223tllrl_closed c223tllrr_closed
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c223tlll c223tllr (by decide +kernel) c223tlll_closed c223tllr_closed
theorem c223tlrll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrll.values = true := by
  decide +kernel
theorem c223tlrlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrlr.values = true := by
  decide +kernel
theorem c223tlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c223tlrll c223tlrlr (by decide +kernel) c223tlrll_closed c223tlrlr_closed
theorem c223tlrrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrrl.values = true := by
  decide +kernel
theorem c223tlrrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrrr.values = true := by
  decide +kernel
theorem c223tlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c223tlrrl c223tlrrr (by decide +kernel) c223tlrrl_closed c223tlrrr_closed
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c223tlrl c223tlrr (by decide +kernel) c223tlrl_closed c223tlrr_closed
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlll.values = true := by
  decide +kernel
theorem c223trllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trllr.values = true := by
  decide +kernel
theorem c223trll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c223trlll c223trllr (by decide +kernel) c223trlll_closed c223trllr_closed
theorem c223trlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlrl.values = true := by
  decide +kernel
theorem c223trlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlrr.values = true := by
  decide +kernel
theorem c223trlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c223trlrl c223trlrr (by decide +kernel) c223trlrl_closed c223trlrr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c223trll c223trlr (by decide +kernel) c223trll_closed c223trlr_closed
theorem c223trrll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrll.values = true := by
  decide +kernel
theorem c223trrlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrlr.values = true := by
  decide +kernel
theorem c223trrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c223trrll c223trrlr (by decide +kernel) c223trrll_closed c223trrlr_closed
theorem c223trrrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrrl.values = true := by
  decide +kernel
theorem c223trrrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrrr.values = true := by
  decide +kernel
theorem c223trrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13263) c223trrrl c223trrrr (by decide +kernel) c223trrrl_closed c223trrrr_closed
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3279) c223trrl c223trrr (by decide +kernel) c223trrl_closed c223trrr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 23488476477
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc333f03f3c033f03cfc0f0f00f3c030f0000c03030cc3c33cf0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f103cf43f31c3cc4cf31003c4c3310ccc403310c0330031c0cc40f31
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc2c3f083ffdc3ff4cffd30008c3fd0cff403fd003f700fdc0ff40ffd
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc3f0ccfc30ff0f03c330f0cccc30330f0cc300f0c0fc3
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 515676477
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f43f1cfc40f13f30031c3c4ccc30300cc0fc003030c00f000303cc
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c3ce033b0cecf3830e003b00ecc08002c0083023c0b30e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 518876477
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fd00f43f1cfc40fd03c4fcc00c4c0c00c0c3033330f1
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0c3cf380c30f0c30ecc38f020c0b302c03b0ce
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 522076477
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303030fcc
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08002c00b0fdcfc403d03f43fd
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c227tll c227tlr
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0c30f3b3cec30c0ce0c3b30e0038f0203083c2c03b0ce
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 525276477
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc400fdc03c403f1c0fc730ccc00c4300c000c030300c33000f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0cc00ec000c03c333c083f02300080f02c3c0b3f02
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 531676477
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4636a536910aed814da4446360536910aeda94da44000a0001030002c6d240c00000000601062800018000011b48600aed8003a44
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x570071dd90000000ca040005a432812a0c000e25518da94a6d02bb60529b4118d814a6d02bb6a529b40a830000281
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 750948230864) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b63672276e800014380003636916000a38d9c88a8c294d8ed2a30a6c7764057014d8ed015ca5363b40540000302
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5429b1b630150d8db1280540071b1b000aa6c6ceddba294a536c6e800294d9dba014a536c6e805294db1ba294a536
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042793862454) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23397604825) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8da36929b100e2a5340a6a94a029400280018000), (unpackWindows 8 3 5 0x4636576ca8c00ae015054180028000), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 750948230864) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042793862454) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23397604825) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 538076477
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc403d0cf70f10cc733103c43f1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b3023c0b0c2c008c020ff73fd0008302
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0f3ce0c3b30ec3380c3
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 541276477
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff433d03f70fd0fc73f1ccc40f1c3c403d
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3c2003b00ecc08f02c008c020c0b0c2
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3300cf03cf38003c00c0c3
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 547676477
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0fc40f1c3c73f13f30c0c3330cf000c0c303fc0031
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f3feccfb0fe0f0cf02c0f8302cff7002cc0833e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 554076477
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f13330fcc00c0c303030031
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c0203f70fdcff7c02
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ec3f833eccf8f3ec0f8c3ef308fc2ff0bc3e
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3fff8cc3f3fb3fe3ffbcc3
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 557276477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc400fdc03c403f1c0fc730ccc00c4300c000c030300c33000f1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0cc03ecc00c03c333c083f02300080f02c3c0b3f02
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 563676477
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6eedafb4c01bb8dbed30b0e8003b4c01ba06bed3006eb5afb4c000a0001430002cf1550c00000000601462800018000013c54600002cf1b7a8
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x335f3ea1000db7cfa8400062a32812a8c000e654000636f99501bb8db5f60aa3000028101ba06b5f6006eb5ad7d801bbb6b5f600000003281
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 759806613464) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e78a96000a39e20a80003e683020000f9e0c0a1db000068e000cd6be7d40036daf9f5000cd7cfb840036df3ee1016006be7d40550000302
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad7cf10c0006df3403015401cf06c00035f3c1b376d8db5af8ddb4f1b6be376c06b5af8ddb35ad6be376db6b5af80553e78dd6
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 952140617406) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23622794977) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4f1b7cf13c576f9b5f300e78dbf6d7b5af035f8db76d6b5ad035a00340018000), (unpackWindows 8 3 5 0x2c3a037405800aa2a8c00180028000), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 759806613464) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 952140617406) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23622794977) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 566876477
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f1c0fc4c3f1cc3c700f10c3c403f1c00c430cccc330300c000c030303c03000f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3c3c0f0cc3c3300fb3f023fc0803c3f3c0b0f0233c0bc002c03f4c00203c083f02
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 570076477
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fdcfc403d03c70f10fc703d
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0c2330b3c2cc08f02cff70020c080c2
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c30cfb33ec3fb0c3
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 573276477
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f433d03f43f10cc40f1c3c73f1
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec30b3c2c0fb302cff70020c08f02
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3c3fb3fe030ccc3
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1856476477
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa830003695ca2c000e2d400c8e324542a0c0000a040000003281001c36caaa00070e32aa8000000006010628000180000a000103000c8db2454
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x194007195b00011929d9c054006d91b000a36c948c00c8e32523065001b6d281940071b4a000119572e728b00038c501500000c08000364a717
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56974521) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7190db200e201b40018000), (unpackWindows 6 3 5 0xc8328015054180028000), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56974521) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 3136476477
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80df57dd0000000ca04aa30003795002037caec410b806fac8000000006014628000180000a0001430aa30000281
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfabf10c055006f91b000a37c98ac00055f84030000842100c00061084030000fc2100c0003e4c817
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afc0df51be4fabc037bf08c21084200018000), (unpackWindows 5 3 5 0x10015455180028000), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 8256476477
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29c32812a0c000da5516ab66d9c02a0c0000a040000003281000a0001030002c14e40c0000000060106280001800001053860116a806d9c0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150d9b616c054006d81b000a36c148c002cdb052301500000c08054360ab3a2a2d36c2aa4a8b0db36d52a2d36cdb54000360a717
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724521650857) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26d98db39b6036c20a7366d00dad8280018000), (unpackWindows 5 3 5 0x1516015054180028000), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724521650857) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10816476477
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcf955f7400000032812a8c000de540033e4cbc101ae37caac006bd5f2ab0000000006014628000180000a0001430aa30000281
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df262b0000f93205c055006f91b00012abe46c0003e4840300012640c0800021084030001242100c00055f2403
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf956af90df2955e01bdf263e48921084200018000), (unpackWindows 5 3 5 0xaa2a8c00180028000), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
