(* CTL7D_965.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 965) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD0RD_1LA0RG_0RF0RC_0LG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_0RD0LD_1RA0LG_0LF0LC_0RG0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_965_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA1LD_0LD0LA_0RA1RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RA1RD_0RD0RA_0LA1LG_1LF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_965_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RB_1RE0LG_1LA0LE_0LG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LB_1LE0RG_1RA0RE_0RG---_1LG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0LF_1LA1LA_1LB0LA_1RA---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0RF_1RA1RA_1RB0RA_1LA---_1LC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_04 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RE_1RE1LG_1RG1LF_---0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LE_1LE1RG_1LG1RF_---0RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_05 : ~halts (TM_from_str "1RB0LE_0RC1LD_0RD1LE_1RE1LB_0RF1LG_1LA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_0LD1RE_1LE1RB_0LF1RG_1RA0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_06 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD0RA_1LB0LD_1RB1LF_0LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1RD0LA_1RB0RD_1LB1RF_0RA1RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_07 : ~halts (TM_from_str "1RB0LE_0RC1LG_0LD0RA_1LA---_1LF0RF_0LC0LG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_0RD0LA_1RA---_1RF0LF_0RC0RG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_08 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD1RA_1RE1RF_1LC1LE_---0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD1LA_1LE1LF_1RC1RE_---0LG_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_09 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RA_0LA---_1LF1RE_1LA1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LA_0RA---_1RF1LE_1RA1RG_1RD1RA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_965_10 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LA0RG_1LF0LC_0LA1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LA_1RA0LG_1RF0RC_0RA1RF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RA_0RF0LA_0LD0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA0LA_0LF0RA_0RD0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA1LA_0RC0LD_0RG0RD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA1RA_0LC0RD_0LG0LD_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0RA_0RE1RA_1LF0LF_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0LA_0LE1LA_1RF0RF_0RA1RF_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_14 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1LC_1LE1RG_1RF0LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1RC_1RE1LG_1LF0RF_0LG1RA_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_965_15 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LB_0RC0LA_1RF0LB_0RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RB_0LC0RA_1LF0RB_0LG---_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_16 : ~halts (TM_from_str "1RB0LE_1LC0LE_1RF0RD_---1LE_1LB0RC_0RG1RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RE_1LF0LD_---1RE_1RB0LC_0LG1LA_1LE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_1LE1LF_1RC1LE_0LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_1RE1RF_1LC1RE_0RG0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_18 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1RB_1LB1RE_1RC0LG_0LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF1LB_1RB1LE_1LC0RG_0RA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA---_1RD0LE_1LB0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA---_1LD0RE_1RB0LG_0LA1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE0LD_1RF0RE_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE0RD_1LF0LE_0LA0RG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0LG_0LD0LA_0RG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0RG_0RD0RA_0LG---_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_22 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_23 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LC_1RD0RB_0RG0RF_1LB1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0RD0RC_1LD0LB_0LG0LF_1RB1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_965_24 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0RD_0LE1LC_1RF1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD0LD_0RE1RC_1LF1RE_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
