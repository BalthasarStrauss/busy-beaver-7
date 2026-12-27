(* CTL7D_5497.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_1RF1RA_1LF0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_1LF1LA_1RF0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5497_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1LD_0LB0LD_1RA---_1RA1RB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE1RD_0RB0RD_1LA---_1LA1LB_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5497_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1LD_0LB0LD_1RA1LA_1RA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE1RD_0RB0RD_1LA1RA_1LA1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0RD_---0LE_1LF1LC_1RG0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LA0LD_---0RE_1RF1RC_1LG0RD_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LD0LB_0LE1RA_1RF1LD_1RD---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RD0RB_0RE1LA_1LF1RD_1LD---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RF0LD_1LE1LF_1RC0LC_1RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LF0RD_1RE1RF_1LC0RC_1LA0RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_06 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RG_1RG0LE_0RG0LF_0LD0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LG_1LG0RE_0LG0RF_0RD0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_07 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LE_1LE1RA_1LC1LF_1RB0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD0RE_1RE1LA_1RC1RF_1LB0LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5497_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_0RF0LE_0LD1LD_1RA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_0LF0RE_0RD1RD_1LA0RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
