(* CTL7D_4109.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4109) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_0RD1RF_0RC---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_0LD1LF_0LC---_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE1LD_0LC0LD_1LF1RE_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LE1RD_0RC0RD_1RF1LE_1RA0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_02 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1LB1RD_1LE0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1RB1LD_1RE0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_03 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_0LA1RD_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_0RA1LD_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LG1LD_1LE0LF_1RF0RA_0LD1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RG1RD_1RE0RF_1LF0LA_0RD1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RE0LD_0RB0LF_1LB1RA_0RG0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LE0RD_0LB0RF_1RB1LA_0LG0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_06 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RD0LB_1RE1RE_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LD0RB_1LE1LE_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4109_07 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RA1LD_0LB1RF_1RF0LC_---1RC_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LA1RD_0RB1LF_1LF0RC_---1LC_1RB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_08 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1LC0LF_1RC1RG_1RF1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1RC0RF_1LC1LG_1LF1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LA1RD_0RB1LE_0LG0LF_1RD0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RA1LD_0LB1RE_0RG0RF_1LD0RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_10 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD0LC_1LE1LD_1RF0LB_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RD0RC_1RE1RD_1LF0RB_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_11 : ~halts (TM_from_str "1RB1RE_1RC---_0LD1RF_1LE1LD_0RF0LG_1RA0LA_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD1LF_1RE1RD_0LF0RG_1LA0RA_1RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_12 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_0RE1RD_0LF0RE_1LF0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0LD0LG_0LE1LD_0RF0LE_1RF0RA_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_13 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_14 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RF_1LG0RA_0LC1RD_1LC0LA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LF_1RG0LA_0RC1LD_1RC0RA_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_15 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LG_0LD1RE_1LF0RF_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RG_0RD1LE_1RF0LF_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4109_16 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD1LB_1LE1RG_1LF0RC_---0LA_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_0LD1RB_1RE1LG_1RF0LC_---0RA_0LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_17 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RD_1RF0LE_1RA1RC_1LG---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LD_1LF0RE_1LA1LC_1RG---_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4109_18 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RF_1LB1LE_1LD0LD_1RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LF_1RB1RE_1RD0RD_1LG0LC_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_19 : ~halts (TM_from_str "1RB1RE_1RC0RB_1LD1RG_1RC0LE_0LC1LF_0RF0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_1RD1LG_1LC0RE_0RC1RF_0LF0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_20 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0LE_1RA0LC_1RD1LG_0RE---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0RE_1LA0RC_1LD1RG_0LE---_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_21 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LF_1LE0LD_0RA1LC_1RE1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0RF_1RE0RD_0LA1RC_1LE1RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_22 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1LE1LD_0RA0LG_0RE1RA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RD1RC_1RE1RD_0LA0RG_0LE1LA_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_23 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0LC1LC_0RA0LG_0RE1RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_0RC1RC_0LA0RG_0LE1LA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4109_24 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1LD_1LE0LD_1LC0LG_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LA1RD_1RE0RD_1RC0RG_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
