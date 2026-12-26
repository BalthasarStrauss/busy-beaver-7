(* CTL7D_2084.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2084) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_00 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LG_1RF0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RG_1LF0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_01 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_1RE0LG_1LF0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LG0LD_1LE0RG_1RF0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_02 : ~halts (TM_from_str "1RB1RC_0LC0RG_0LD1LC_1RE0LE_1RF1LG_1LA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_0RD1RC_1LE0RE_1LF1RG_1RA1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_03 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RE_1RE1LD_0RG0LF_0LD1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LE_1LE1RD_0LG0RF_0RD1RF_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_04 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE1RD_1LG1LF_0LE0RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE1LD_1RG1RF_0RE0LE_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1LD0LA_1LF1RA_1LG0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1RD0RA_1RF1LA_1RG0RF_1RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_06 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RA_1LE0RG_1LF1LF_1RD1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LA_1RE0LG_1RF1RF_1LD1RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2084_07 : ~halts (TM_from_str "1RB1RC_0RC0LA_1LD0RF_0LE0LD_0RG1LF_0LE0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_1RD0LF_0RE0RD_0LG1RF_0RE0RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1LC_0LE0LD_1RF0RB_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1RC_0RE0RD_1LF0LB_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_09 : ~halts (TM_from_str "1RB1RC_0RC1LD_1LD0RG_0LE0LF_1LB1LA_0LD---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_1RD0LG_0RE0RF_1RB1RA_0RD---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_10 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RD_1RA0LE_1RD0LF_1RD1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD1LD_1LA0RE_1LD0RF_1LD1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_11 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0RD_1LC1RA_1LF0LC_1RG1RE_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RE0LD_1RC1LA_1RF0RC_1LG1LE_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_12 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RE0LD_1LC0LC_0RF0RG_1LD---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_1LE0RD_1RC0RC_0LF0LG_1RD---_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_13 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0LE_0LA1LC_1LF1LA_---0LG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0RE_0RA1RC_1RF1RA_---0RG_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_14 : ~halts (TM_from_str "1RB1RC_1LC---_0RG0LD_1LE0LA_0LF0RF_1LG1RB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LG0RD_1RE0RA_0RF0LF_1RG1LB_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_15 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1LE1LC_0RF1LE_0LG0LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1RE1RC_0LF1RE_0RG0RF_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_16 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1RF1LE_1LF1LD_0LA0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1LF1RE_1RF1RD_0RA0RG_0RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2084_17 : ~halts (TM_from_str "1RB1RC_1LC---_1LF0LD_0LE1LC_1RA0RG_1RG1LD_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RF0RD_0RE1RC_1LA0LG_1LG1RD_1RF1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_18 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LG1RD_0RC1LE_---0LF_1RD0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1RG1LD_0LC1RE_---0RF_1LD0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_19 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RA0LE_0RA1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LA0RE_0LA1LF_1LE---_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_20 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_0LB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_21 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0RA_0RA0LE_1LC0LG_0LC0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0LA_0LA0RE_1RC0RG_0RC0LD_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_22 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RG_0RA0LE_0LF1LD_1RA0LF_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LG_0LA0RE_0RF1RD_1LA0RF_0RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_23 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_1RB0LD_0LG0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_1LB0RD_0RG0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2084_24 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RA_0RF1LE_1LB1LF_1RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LA_0LF1RE_1RB1RF_1LA1RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
