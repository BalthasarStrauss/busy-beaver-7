(* CTL7D_6618.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6618) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_0LC1LG_0RB0RA_0RC---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LE0RD_0RC1RG_0LB0LA_0LC---_0RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_01 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LA0LD_1LE0RD_1LC0RC_0RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RA0RD_1RE0LD_1RC0LC_0LG0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_02 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0LA_0LF0LE_0LC1LD_0RB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0RA_0RF0RE_0RC1RD_0LB0RG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_03 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1LE1LD_1RC0LF_0LD1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD1LA_1RE1RD_1LC0RF_0RD1RE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0RE_1RE0LB_0LF1LE_0LA1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0LE_1LE0RB_0RF1RE_0RA1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_05 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RF_1RA0LD_1LD---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LF_1LA0RD_1RD---_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6618_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LC1LD_1LF1RE_0RA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE1RD_0RC1RD_1RF1LE_0LA0LB_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6618_07 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LB_1RB0LE_1RF1LD_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1RB_1LB0RE_1LF1RD_0LA0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
