(* CTL7D_6218.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6218_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_0LB0RC_0RA0LA_0RG---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_0RB0LC_0LA0RA_0LG---_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6218_01 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD---_0LE1RA_0RD0LF_1LG0RC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1LD---_0RE1LA_0LD0RF_1RG0LC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6218_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0RB_1LE0LD_0RB0LF_0LD0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0LB_1RE0RD_0LB0RF_0RD0LF_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
