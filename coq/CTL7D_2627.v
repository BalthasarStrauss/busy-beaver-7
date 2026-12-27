(* CTL7D_2627.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2627) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_00 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LA_1RE1LD_0LF0RA_0LC1LF_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RA_1LE1RD_0RF0LA_0RC1RF_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_01 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1RC_1LE1LG_0RA0LF_0LD0LF_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD1LC_1RE1RG_0LA0RF_0RD0RF_0LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2627_02 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1LE_1LB1LD_1RG0RF_---1RA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1RE_1RB1RD_1LG0LF_---1LA_1LE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_03 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RA_1LE0LD_0LF0LE_1RF0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LA_1RE0RD_0RF0RE_1LF0LB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA---_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2627_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LD_0RA0LE_0LF1LE_1LD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RD_0LA0RE_0RF1RE_1RD0RF_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_07 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LC1LD_1LE1LA_0LF1RG_0LD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LB_1RC1RD_1RE1RA_0RF1LG_0RD0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_08 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RA_---0LE_1RB0LF_1LB1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LA_---0RE_1LB0RF_1RB1RG_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2627_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
