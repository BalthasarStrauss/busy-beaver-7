(* CTL7D_6895.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6895) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_00 : ~halts (TM_from_str "1RB0LB_1RC0LD_0RD0RG_1RE1RA_1LF1LA_---0LE_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_0LD0LG_1LE1LA_1RF1RA_---0RE_1RE1LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_01 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RG_1LB0RF_0LA1LA_0RF1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD1LG_1RB0LF_0RA1RA_0LF1LC_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_02 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD---_0RD1RE_1RF0RC_1LB1LD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RD---_0LD1LE_1LF0LC_1RB1RD_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6895_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LG0LD_0RE0LA_1LA---_0RC0RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1RG0RD_0LE0RA_1RA---_0LC0LF_0RE1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6895_04 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RF0LD_1RE1LD_0RC1RF_1LA0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LG_1LF0RD_1LE1RD_0LC1LF_1RA0LA_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_05 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF1LC_1RG1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF1RC_1LG1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_06 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE1LG_0RF0LE_1LC1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE1RG_0LF0RE_1RC1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_07 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE1LG_0RF1LC_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE1RG_0LF1RC_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_08 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA0LF_1LC1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA0RF_1RC1RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_09 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA0LF_1LC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA0RF_1RC1LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_10 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE0LG_1RA1LF_0LD0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE0RG_1LA1RF_0RD0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_11 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE1LG_1RA0LF_1LC1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE1RG_1LA0RF_1RC1RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_12 : ~halts (TM_from_str "1RB0LC_0RC0LF_0LD0RE_1LE0LG_1RA1LF_0LD0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_0RD0LE_1RE0RG_1LA1RF_0RD0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD1LC_1RE1LA_1LA0RF_0RG1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD1RC_1LE1RA_1RA0LF_0LG1RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD1LC_1RE1LA_1LA0RF_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD1RC_1LE1RA_1RA0LF_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_15 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LD1LA_0RG0RF_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RD1RA_0LG0LF_1LA0RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_16 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LD1LA_1RG1LB_1RA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1RD1RA_1LG1RB_1LA0RF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_17 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1LC_0RE1RF_1LB1LF_0RG1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1RC_0LE1LF_1RB1RF_0LG1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6895_18 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RE_1RE0LD_1LF0RC_1RG0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0LE_1LE0RD_1RF0LC_1LG0RG_1LB1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6895_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LC_1LE---_1LA1RG_0RC0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD0RC_1RE---_1RA1LG_0LC0LG_1RD1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6895_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_0LE1RG_1LA1LD_0RC---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_0RE1LG_1RA1RD_0LC---_0LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_21 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LD1LF_1RE---_1RA0RE_0LG0RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RC_1RD1RF_1LE---_1LA0LE_0RG0LB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LE_1LB1RD_1LG0LF_---0RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RE_1RB1LD_1RG0RF_---0LA_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_23 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_1RE---_0LE1LF_1LA0RF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_1LE---_0RE1RF_1RA0LF_1LF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6895_24 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_0LE0RF_---1RC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_0RE0LF_---1LC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
