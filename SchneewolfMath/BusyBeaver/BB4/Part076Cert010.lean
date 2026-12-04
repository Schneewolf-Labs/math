import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c775M : Machine 4 := unpackMachine4 4353895287
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4f0cf300c0c0333f000303c000000c003c00cc0
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3f30303cb003c30cc320cc8f3d30f433d00c8f32
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 5633895287
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0cc403d0330c0c3c300313303f000303c000000c003c03cc0
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f030c303cc0f0c3000cf3203c8c323cf40320ccb003
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 8193895287
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203cb00303300310003c003030c3d
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 9473895287
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203cb00303300310003c003030c3d
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 10753895287
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43313030f0c0333f000303c000000c003c03cc0
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3f003cc0f0c330c8f3230f4f3d00c80f2
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 12033895287
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43313030f0c0333f000303c000000c003c03cc0
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30fc00f303c30cf3203c803230f4f3d30c8003
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 14593895287
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330031f300c0c3c33f000303c000000c003c00cc0
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33fc00f303c30cc323cc833d00f4c3d3cf40f2
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 17153895287
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203cb00303300310003c003030c3d
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 20993895287
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f0c03300310303cc00003c00fc00c0c
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f0c300fc0f23cf4c323ccb003
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 23553895287
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203cb00303300310003c003030c3d
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 24833895287
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3c300cc00c4cc0f303f000003c000300c0c
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff303030f0c33cc80f23cf4c320ccb003
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 1793903287
noncomputable def c786tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee956b58546ba55ad61524d68000b28749a0002ca21268000b28000f6ad5c500768000b28000000004000038002714000f5ad5c51ad68000b28
noncomputable def c786tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba40001160ee900168546ba4005a15250900168543ba40b56151ae902d58543ba56ad6151ae95ab585494256ad615250902d5854
noncomputable def c786tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545127479380) c786tllll c786tlllr
noncomputable def c786tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d26d6b5764849b5ad5d90ed6d6b57646b5b5ad5d924d6d6b5764749a0021d9212680087643b5a0021d91ad68008764935a0021d90076d6b5764
noncomputable def c786tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x749a0b55d90ed682d57646b5a0b55d924d682d5764749b6ad5d92126dab57643b5b6ad5d91ad6dab5764935b6ad5d9007682d5764
noncomputable def c786tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31904716644) c786tllrl c786tllrr
noncomputable def c786tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545036559448) c786tlll c786tllr
noncomputable def c786tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24d6d6b5ab5749b5ad6ad4076d6b5ab53b5b5ad6ad5ad6d6b5ab500015ad6a7400002d5a9d00000008a0400056b528100016ad4a04003d6b5ab5
noncomputable def c786tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x849b6ad6ad5ad6dab5ab5935b6ad6ad5d26dab5ab5000f6ad6ad4076dab5ab53ba55ad6ad5ae956b5ab594255ad6ad4ed6dab5ab5
noncomputable def c786tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278168418997) c786tlrll c786tlrlr
noncomputable def c786tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba40b56ad5d2682d5ab5849a0b56ad4ee902d5ab53b5a0b56ad5ad682d5ab56ba56ad6ad65095ab5ab501da0b56ad64d682d5ab5
noncomputable def c786tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b5c0023324ee90016ab56ba4005aad65090016ab5935a005aad5d268016ab5000e005aad4ed68016ab56b5a005aad61268016ab5
noncomputable def c786tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545039530677) c786tlrrl c786tlrrr
noncomputable def c786tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024713251509) c786tlrl c786tlrr
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278080468836) c786tll c786tlr
noncomputable def c786trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x775ab5cc93b5d6ad73264d756b5cc974a15ad732612856b5cc901dd5ad7324ed756b5cc9935c0023325d280008cc984a00023325ad756b5cc9
noncomputable def c786trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e0a4d702d5cc974a00b5732612802d5cc901dc0b57324ed702d5cc9935d6ad7325d285ab5cc984a16ad7325ad702d5cc9
noncomputable def c786trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844515134665) c786trlll c786trllr
noncomputable def c786trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x935a0465ae807681196ba3b5a0465ae9ad681196ba935a0029ae9d26800a6ba000e0029ae8ed6800a6ba6b5a0029aea126800a6ba
noncomputable def c786trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db6ae5ae9d26d6b96ba849b5ae5ae8003dab96ba3b5b5ae5ae9ad6d6b96ba849a0465ae8003d6b96ba01db5ae5aea4d6d6b96ba
noncomputable def c786trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003200743098) c786trlrl c786trlrr
noncomputable def c786trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90854274) c786trll c786trlr
noncomputable def c786trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x250901196c23ba55ae5b0a509000a6c23ba40465b09ae901196c2849b6ae5ae8ee9000a6c26b5b6ae5aea4d6dab96ba749b6ae5ae9ae9000a6c2
noncomputable def c786trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b5d5ad655e4d7000052301dd5ad655ced756b595794256ae5b08077000050b94255ae5b08ee95ab96c26ba56ae5b09ad70000523
noncomputable def c786trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849342793410) c786trrll c786trrlr
noncomputable def c786trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b5c0b5655dd285ab595784a16ad655c07702d59573b5d6ad655dad75ab595774a15ad655e12856b595701dd6ad655e4d75ab5957
noncomputable def c786trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x84a0000156dd28001695784a0005a55dd28000055b3b5c005a55dad70016957935c0b5655dd2802d595784a00b5655e4d70016957
noncomputable def c786trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844422990167) c786trrrl c786trrrr
noncomputable def c786trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2531705706839) c786trrl c786trrr
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019747210938) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844420054217) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5816adab5ad6a00200010000), (unpackWindows 17 3 5 0x4a126ba4774a1283a50935cd6b8ed700ee849ae9364d6b5ad3b5a03b40038000), c786t⟩
theorem c786tllll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tllll.values = true := by
  decide +kernel
theorem c786tlllr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlllr.values = true := by
  decide +kernel
theorem c786tlll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545127479380) c786tllll c786tlllr (by decide +kernel) c786tllll_closed c786tlllr_closed
theorem c786tllrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tllrl.values = true := by
  decide +kernel
theorem c786tllrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tllrr.values = true := by
  decide +kernel
theorem c786tllr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31904716644) c786tllrl c786tllrr (by decide +kernel) c786tllrl_closed c786tllrr_closed
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545036559448) c786tlll c786tllr (by decide +kernel) c786tlll_closed c786tllr_closed
theorem c786tlrll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrll.values = true := by
  decide +kernel
theorem c786tlrlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrlr.values = true := by
  decide +kernel
theorem c786tlrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278168418997) c786tlrll c786tlrlr (by decide +kernel) c786tlrll_closed c786tlrlr_closed
theorem c786tlrrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrrl.values = true := by
  decide +kernel
theorem c786tlrrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrrr.values = true := by
  decide +kernel
theorem c786tlrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545039530677) c786tlrrl c786tlrrr (by decide +kernel) c786tlrrl_closed c786tlrrr_closed
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024713251509) c786tlrl c786tlrr (by decide +kernel) c786tlrl_closed c786tlrr_closed
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278080468836) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trlll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trlll.values = true := by
  decide +kernel
theorem c786trllr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trllr.values = true := by
  decide +kernel
theorem c786trll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844515134665) c786trlll c786trllr (by decide +kernel) c786trlll_closed c786trllr_closed
theorem c786trlrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trlrl.values = true := by
  decide +kernel
theorem c786trlrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trlrr.values = true := by
  decide +kernel
theorem c786trlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003200743098) c786trlrl c786trlrr (by decide +kernel) c786trlrl_closed c786trlrr_closed
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90854274) c786trll c786trlr (by decide +kernel) c786trll_closed c786trlr_closed
theorem c786trrll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrll.values = true := by
  decide +kernel
theorem c786trrlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrlr.values = true := by
  decide +kernel
theorem c786trrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849342793410) c786trrll c786trrlr (by decide +kernel) c786trrll_closed c786trrlr_closed
theorem c786trrrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrrl.values = true := by
  decide +kernel
theorem c786trrrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrrr.values = true := by
  decide +kernel
theorem c786trrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844422990167) c786trrrl c786trrrr (by decide +kernel) c786trrrl_closed c786trrrr_closed
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2531705706839) c786trrl c786trrr (by decide +kernel) c786trrl_closed c786trrr_closed
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019747210938) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844420054217) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 8193903287
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d03c43f13f30f0c3330031ff03f00f303c000000c003c00c0c
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0c3cf0f30fc00c0f20fc8c323cf40fd3ccb303
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 10753903287
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf40313330fcc0fc7fc03033f000003c00f300f0c
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f003cc0c0f230c8f320fcb0c3
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 20993903287
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d03c43f13f30f0c3330031ff03cc03f03f000003c003300c0c
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff0c3cf0f33fc00c0f20fc8c323cf40fd3ccb303
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 23553903287
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd30f40310fc7c3d3f30cccf330c0c0003c00f033fcc
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cff2ffcb03ff3c80f233c8c323ff7ffdf0c83f2
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 533111287
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c33f000003c000c03cc0
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0c0f23cf4c323cc80ce
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 536311287
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f0c00c7cc00003c00fc00c0c
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0c0f23cf4c323cc80ce
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 539511287
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3030f0c00c4cc00003c00fc03cc0
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3033b003cc0cf323cf4c320cc80f2
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 542711287
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300313c03f000000c00f003cc0
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0030c0f3033cc80f23cf403230c80ce
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 565111287
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c30031f3003c00003c00fc03fc0
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30c0f23cf4c323cc80fe
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 574711287
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f7fc03030f0c3303cc00003c00fc00fc0
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f003cc0f0c33cc80f23cf4c320cc80fe
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 1793919287
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d3c30c0c0c30031f303f003303c000000c003c0000c
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3033f303c00c303030cf3203c8c323cf40320cc8003
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 3073919287
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f0c00c403d3303cc00003c00fc00c0c
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f303030f0c33cc80f23cf4c320ccb003
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 5633919287
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d00f4f0c00c4c3df303f003303c000000c003c00c0c
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f033f0c3cc0c0c3003c003c00cf3230c833203c8303
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8193919287
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c33f000003c000c03cc0
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f303c30c0f23cf4c323ccb003
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 9473919287
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f0c00c7cc00003c00fc00c0c
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f303c30c0f23cf4c323ccb003
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 10753919287
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c00c4c3d3303cc00003c00fc00c0c
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcc0c0c3c30c0f230c83323ccb003
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 12033919287
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d3030f0c00c7f003303c000000c003c03cc0
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c0cf0c0f303030cf3203c8c323cf40320ccb003
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 14593919287
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80f2c00c0310003c003030c3d
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 15873919287
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80f2c00c0310003c003030c3d
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 20993919287
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c30031f3003c00003c00fc03fc0
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc0f0c3cf0c0f23cf4c323ccb003
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 24833919287
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f433d3030f0c00c7cc03f03f000003c003303fc0
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c303fc0c3c30c3c303cb00330c83323ccb303
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 1857767287
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc0300c400030300f2
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 4417775287
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 4417815287
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 4417823287
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 4417831287
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 4417895287
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00c43310300cc00000c003c00c0c
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0cf03c30f00300c833203c8c03
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 4417903287
noncomputable def c814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x31cc330f0ccfc333300c0000030000c03030cc
noncomputable def c814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb003d000cbc0f1003c700f1303c4003d
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c814tll c814tlr
noncomputable def c814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f230fcbc3f20cfc803f2c03c8c0f2f03cb03f2
noncomputable def c814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f000f3003f3003fcfc8c0030c00c000f
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c814t⟩
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tll.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tlr.values = true := by
  decide +kernel
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trl.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814trr.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 4417911287
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c403d0000c003030032
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 4417919287
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803100f433d3300c0c0000c003c00f0c
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03030f0c3300c30303c8003c00f303
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 8257767287
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc0300c400030300f2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 9537767287
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc0300c400030300f2
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 10817775287
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 10817783287
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 10817791287
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 10817799287
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c0f2000f00300c400d0000c003030032
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 10817815287
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 10817823287
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 10817831287
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c400d0000c003030032
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 10817839287
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003c0f2000f00300c400d0000c003030032
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 10817855287
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c403d0000c003030032
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 10817871287
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d000c4003d0c0f7f0000000030003c000300c
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0030c00ff032000c830323c0c800f2
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 10817879287
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c403d0000c003030032
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 10817895287
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f0c00c40c00000c003c00c0c
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf03c30cc0300c80f2c00f303
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 10817903287
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033cc0ff00f000000c00f003f00
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf403d30f40f13330fcc00c43f1
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c831tll c831tlr
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c00fc30f3c3c03f303c00cc0303c803230c8f320fc8f03
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 10817911287
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc0300c403d0000c003030032
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 10817919287
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c403d00c8c0c0000c003c00f0c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c00cc030c0cf03
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 14657775287
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310000c00303000d
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 14657815287
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310000c00303000d
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 14657823287
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310000c00303000d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 14657831287
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc0300c400d0000c003030032
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 14657895287
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03c30cc0303cb003cc0c3313c3003103000003000f00303003d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 14657911287
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cb003300c0310000c00303003d
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 15956967287
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0f0c3300c0cec00f3033cc403130c4c0c00003003c300f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 15960167287
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0f0c3300c0cec00f3033cc4c310cc4f0c0000c0c00c40f2
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 15988967287
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc4f0c00003c03030031
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3cf0f30303fb003300cf03
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 15995367287
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc83031cc0c400f23c333f0cc00000300c0c3300031
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc3003000fcc03f303fbc0fe3cfcbf3f2003f8c003
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 15998567287
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc40f203f80310000c0c3c30c31
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c3cf0cf03300c303cc0f0c3
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 17217815287
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f03c8003c00c031303400c0003c003030c32
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 17217823287
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc3203cb00300c400d0003c003030c0d
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 17217895287
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc3203cb00303300310003c003030c3d
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 21057767287
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300ff303c00cc033c0c0310cc4c0c00000c03c300f2
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 22340967287
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc00c3f20f38c0333c403103c40cc0000c0c33300f2
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 22350567287
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cf10fc4ff13f300310000c0c33300f1
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0f3b003300f03f
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 22356967287
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f203c4cf13fc4ccc3f30c0c00003003c30031
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 22360167287
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f203c4cf13fc4fcc00c4f0c0000c0c3330331
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 22366567287
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc83ce33c4ff103c8fcc00c4f0c0000c0c33300f1
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30c303c00cc03cc0f3c3
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 22372967287
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0030fc83fe300c0f133c4ccc0000c0c00c40f2
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 22388967287
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40f20cc40f133c4ccc3f30c0c00003c03c30031
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30cc030ffb003cc0f3c3
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 22392167287
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc4fcc0000c0c3330031
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc030fc83fec00c03f
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 22395367287
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4fcc0000c0c3330031
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc030fc83fec00c03f
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 22398567287
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe000c0f233c4ff10fc8fcc00c4f0c0000c0c33300f1
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccff0c30f0f303300c3033c0f3c3
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 23617767287
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc00cc0300c400030300f2
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 705775287
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0cf0f2c0340f233c8031c0c4c0c0000c00f03000d
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 705815287
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03300034c00d003c8300c000003000cc0000031
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 725023287
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033f0033033000000c000c00f00
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c703130c7f0c0c3330c3c30031
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c830dc034c0df03730d
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cfcce033b0ce333b033
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 728223287
noncomputable def c863tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33c0c3c30cc00000c003c00c0c
noncomputable def c863tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34f31fcc4331c0c4c31f0c7331
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c863tll c863tlr
noncomputable def c863trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbf0d03cb30d3037c0d0c34f0d
noncomputable def c863trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccccef3c80cec33bcce
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tll.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tlr.values = true := by
  decide +kernel
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863trl.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863trr.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 731423287
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032cc34f0dfc34c0df03400d30c7c31c03430d
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 734623287
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031030c4300c0f0300031ccc0030c0000033000cf00330c0
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cccc033330cc033330c3400f230034cc0d00c3400ce
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 725031287
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc030c0cfc00cc00030300cc00c000003000f000f00
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d3034c31f0c400dfc300310c3330c3c33031
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3c8c32f0c80320c3730dc0c80f2
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf333333bccef0380cec338033
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 728231287
noncomputable def c867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c4c0cf030f0c3c03f000000c00f000cc0
noncomputable def c867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03400dc034c0dccc4f3130c7c310cc7f31
noncomputable def c867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c867tll c867tlr
noncomputable def c867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc3203cb0f200cb032cc34f0dfc34c32
noncomputable def c867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfccec0cf333033b0cec038c0ef038cce
noncomputable def c867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c867trl c867trr
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tll_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tll.values = true := by
  decide +kernel
theorem c867tlr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tlr.values = true := by
  decide +kernel
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c867tll c867tlr (by decide +kernel) c867tll_closed c867tlr_closed
theorem c867trl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867trl.values = true := by
  decide +kernel
theorem c867trr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867trr.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c867trl c867trr (by decide +kernel) c867trl_closed c867trr_closed
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 734631287
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0330003800330c0c8300d000c800f200034300c000c730000000030003c000c00d
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 757031287
noncomputable def c869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30000300fc000cc0333003c0003c00000003000cc0033c00
noncomputable def c869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034003100cc4000d0f0333c0ccc300300ccc030330c
noncomputable def c869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c869tll c869tlr
noncomputable def c869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c30d000c830320f0373c0dcc0340c0d33034030d
noncomputable def c869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ccc033330ccc333033c8003e0f0cb3c32003c8c03e
noncomputable def c869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c869trl c869trr
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c869t⟩
theorem c869tll_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tll.values = true := by
  decide +kernel
theorem c869tlr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tlr.values = true := by
  decide +kernel
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c869tll c869tlr (by decide +kernel) c869tll_closed c869tlr_closed
theorem c869trl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869trl.values = true := by
  decide +kernel
theorem c869trr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869trr.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c869trl c869trr (by decide +kernel) c869trl_closed c869trr_closed
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 763431287
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300cc300d0c0c800f20c03000310000330003c000c00d
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 766631287
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f30c0c800f2000f8003130034f0000000330000c030300d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 1985839287
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003c300d003c8c0330c03000310000330003c000c00d
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 8385839287
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003c300d003c8c0330c03000310000330003c000c00d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 9665839287
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003c300d003c8c0330c03000310000330003c000c00d
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 10945839287
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf300cc3033003c8300d000c8003300034300c000c730000000030003c000c00d
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 21185839287
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30000300fc000cc0333003c0003c00000003000cc0033c00
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034003100cc4000d0f0333c0ccc300300ccc030330c
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc30d003c80cf20f0373c0dcc0340c0d33034030d
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fcc333303cc003f330cc3c330c0cf3033030cf3c33
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 23745839287
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033000fc300d003c8c0330c03000310000330003c000c00d
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 725063287
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3003f00cfc0330c000c003300000033000cf0033300
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33331030c73c310ccc40031cff00300c0f0333031
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf40c3d330f4c33dccfc73ff1cfcc730f1cf3c4c03d
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33300cccc3330cccc3ce303380cce33338cfce
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 728263287
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc40031cc0c40331cc030330c0000330000c033330c
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf333338c033303ccc0ce300f400f2033c80cce
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 705895287
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc333cc00c033300ccc3000cc00000330000c3003cc0
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc0cf2300ccc0f300cf4c33d000c40331300f400f2
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 725103287
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f030003103c033f00000033000cf00333c0
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3300f38c033330cccf3d0f3c4c03d330f400f2
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 705911287
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0cf0f2c0f40f233c8031c0c4c0c0000c00f03003d
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 705919287
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f7c0c0000c003030031
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c3c8cf2f3c80f3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 779439287
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2f0c400dc034031c0c4c0c0000c00f030c31
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec33800e33cbcf2c038cce
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 8462567287
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f00338c0ce300cc3031cc0c4300c00000c000000c400f2
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 22542567287
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313f33fcc00c4ccc0000c0cf033ccc
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2cfc4ff1ffc7cf103c70f133c43f1
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ceffc80cec33b3f233cbcf20fc8ff2
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3bfcec0cf03f
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 788975287
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33331cfcc40c31000c73031cf0c43f000c030330000000030003c003c0c
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33333cccc03330f38cfce330cc00f23033b3ff1cf3c733f103034ccce
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 788983287
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc30f00c0cc30f300000003300ccc00300c
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034c331cc0340331000c4c031cc0c70331
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cb30f2033c800f2f30343c0dcf03430f2
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cfc033303cfc0ce0f3cb3cf230338c033
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 788991287
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30338c03300c340332003c80031cc0c430c00000033000c0300c0d
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 788999287
noncomputable def c890tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c43c0c000c43f0000000330003c00300c
noncomputable def c890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc43cf1cf3c430f1cf0c73331cfcc730f1
noncomputable def c890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c890tll c890tlr
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cccc33303ccccc3333f38c03300cccc3ce3333803ce003c83ff1cffc40c0d303380fce
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c890t⟩
theorem c890tll_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tll.values = true := by
  decide +kernel
theorem c890tlr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tlr.values = true := by
  decide +kernel
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c890tll c890tlr (by decide +kernel) c890tll_closed c890tlr_closed
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 789015287
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfc0000cc030300cc00c000003000f000f00
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10037c313cc4cf100c7031cc30f0cfc30c31
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b0f233cbcf23334fcd3037c0d3c340f2
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f300cf033f3383cecf38333
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 789023287
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33c0c0c3330c3c03f000000300cc00c0c
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ff1003700df0c4f3100c703130c4cf1
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b0f233cbcf23334fcd0c3730d3c340f2
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3cf3b033333bcce0f3b333
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 789031287
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3c00300cc00c000003000f003f00
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c34ccd303400dc037c0d33c7c313cc7031fc3003130c4ff1
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3b30e303800ec03bc0e33c80f2c3c8c3200cb032f0cbcf2
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f30ccf333c3cf3ce00cfccec338cce0f3b033
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 789039287
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f1cccc73f310f0c73031030c73c31000c4300c0f03033000000003000fc003031
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cccfce000cccc333333800ce303380c0dccfc73ff1003c8c3ce
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 789055287
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033030f400f23033800310000033000c0333031
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 789063287
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300310c3330c3c33f00303330000003003c03c0c
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403dfcc4cf130c7c313cc7cf1
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c896tll c896tlr
noncomputable def c896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cec3c8cf2f3c8ffdfff4cfd3cf7f3df3f40f2
noncomputable def c896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f33f3bfcef3383cecf3b033
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896trl.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896trr.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 789071287
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3d3f0f73031fc0300031030f4f0c0fc300f300000003300fcc00300c
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033f00ccc0ce3c3cbf0f2f0338f332fcccbf33d0ccf4f33d0ccc800f2
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261181) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261181) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 789111287
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33c0c0c3330c3c03f000000300cc00c0c
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d33c4ff100f7c3100c703130c4f31
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338cf2f3c80ce3ff40f2f0f4f3d33f70f2
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf033f3383cecf3b333
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
