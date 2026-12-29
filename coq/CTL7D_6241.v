(* CTL7D_6241.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6241) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6241_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LD1RD_0LE1RE_1LD0LA_1RG---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RD1LD_0RE1LE_1RD0RA_1LG---_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6241_01 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RG0LD_0LE---_0LF1LA_1LB0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LG0RD_0RE---_0RF1RA_1RB0LG_1RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6241_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1LE0LD_0LC0RC_0RB1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LF0RD_1RE0RD_0RC0LC_0LB1LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
