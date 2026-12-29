(* CTL7D_6910.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6910) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1RB0LF_1LG0LB_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1LB0RF_1RG0RB_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_01 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD0LE_1LA---_1RF0LF_1RA1LG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD0RE_1RA---_1LF0RF_1LA1RG_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LE_1LD1LA_0LF0RC_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RE_1RD1RA_0RF0LC_0LG1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0RC_1RG1LF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0LC_1LG1RF_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RC_0LA1RF_1RB0LB_1RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LC_0RA1LF_1LB0RB_1LB0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_05 : ~halts (TM_from_str "1RB1LE_1LB0LC_1RD1RE_1RA---_0RF0RB_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0RC_1LD1LE_1LA---_0LF0LB_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_06 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LE_0LA1RC_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RE_0RA1LC_1RF0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_07 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD0LC_1LE0RB_0LB0LF_0RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD0RC_1RE0LB_0RB0RF_0LD1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RE0LG_---1RF_0LF1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LE0RG_---1LF_0RF1LA_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RC1RD_1LE0RB_1LF0LE_1LA---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LC1LD_1RE0LB_1RF0RE_1RA---_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_10 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1LG_1LE1LD_0RF0LC_1RG1RE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0RD1RG_1RE1RD_0LF0RC_1LG1LE_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_11 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_0LE1RE_1RF0LG_0RG1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0RA_0RE1LE_1LF0RG_0LG1LB_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6910_12 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RA_1LB0RA_1RA0LF_0LG0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LA_1RB0LA_1LA0RF_0RG0RD_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_1LE---_0LF1LE_1LA0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0LG_1RE---_0RF1RE_1RA0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_14 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1RF_1LE0LE_1LB0RD_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1LF_1RE0RE_1RB0LD_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6910_15 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA0LA_0RD0RF_1LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA0RA_0LD0LF_1RA0RF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_16 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RA_0LA0LF_1LC0RA_---1LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LA_0RA0RF_1RC0LA_---1RD_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_17 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0RA_0LA0LF_1RA1LC_---1LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD0LA_0RA0RF_1LA1RC_---1RD_0LC1LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_18 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0RG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0LG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6910_19 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RA1RD_0LE1RB_1LA0LF_1LD---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_0LA1LD_0RE1LB_1RA0RF_1RD---_1RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_20 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD0RD_1LE0LG_1RA1LC_0LE0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD0LD_1RE0RG_1LA1RC_0RE0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_21 : ~halts (TM_from_str "1RB1LF_0RC0LD_1LD1LE_0LE1LB_1RG1RF_1LA1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1RD1RE_0RE1RB_1LG1LF_1RA1LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_22 : ~halts (TM_from_str "1RB1LF_0RC0LF_0LD0RD_1LE0LG_1RA1LA_0RC0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_0RD0LD_1RE0RG_1LA1RA_0LC0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6910_23 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD---_1LE0LE_0RA1LD_0LE0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD---_1RE0RE_0LA1RD_0RE0LG_0LD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6910_24 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LA_1RE0LC_1LC0RE_0LE0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RA_1LE0RC_1RC0LE_0RE0LA_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
