(* CTL7D_642.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 642) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_00 : ~halts (TM_from_str "1RB0RE_1LB0RC_1LD1RD_1LE0RG_1LF1LE_0LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_1RD1LD_1RE0LG_1RF1RE_0RA0RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_01 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD---_1RG0LE_1LD1LF_0RG0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD---_1LG0RE_1RD1RF_0LG0RD_0LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_02 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD1LF_1LG0LA_1RC0LC_---0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD1RF_1RG0RA_1LC0RC_---0RE_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_03 : ~halts (TM_from_str "1RB0RE_1LB1RC_1RA1LD_1LC0LC_1LB1LF_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_1LA1RD_1RC0RC_1RB1RF_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_04 : ~halts (TM_from_str "1RB0RE_1LC---_0LC1LD_1RA0LG_1RA1RF_0LG0LC_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RC1RD_1LA0RG_1LA1LF_0RG0RC_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_05 : ~halts (TM_from_str "1RB0RE_1LC---_0LD0LC_0LE0LG_1RE1RF_0RA1RF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD0RC_0RE0RG_1LE1LF_0LA1LF_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_06 : ~halts (TM_from_str "1RB0RE_1LC---_0LD0LC_1RC0LE_0LF0RB_1RF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD0RC_1LC0RE_0RF0LB_1LF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_07 : ~halts (TM_from_str "1RB0RE_1LC---_0LD0RC_1LE1LD_0RF0RG_1LB1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD0LC_1RE1RD_0LF0LG_1RB1RG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_08 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA0LG_0RC0RF_0LC1RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA0RG_0LC0LF_0RC1LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_09 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA0LG_0RC0RF_0LC1RC_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA0RG_0LC0LF_0RC1LC_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_10 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA0LG_1RA0RF_0LC1RC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA0RG_1LA0LF_0RC1LC_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_642_11 : ~halts (TM_from_str "1RB0RE_1LC---_0LE1LD_1LC0RA_1RF0LD_1RC1RG_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RE1RD_1RC0LA_1LF0RD_1LC1LG_1LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_642_12 : ~halts (TM_from_str "1RB0RE_1LC---_0LF0LD_1RE1LD_0RF0LG_0LD1RA_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RF0RD_1LE1RD_0LF0RG_0RD1LA_0LF0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_13 : ~halts (TM_from_str "1RB0RE_1LC---_0RA1LD_0RE0LA_1RF0LB_0RG1RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LA1RD_0LE0RA_1LF0RB_0LG1LD_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_14 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LC_0LE0LF_1LF1RE_1RA1LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RC_0RE0RF_1RF1LE_1LA1RG_0RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_15 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1LD_1RA0LG_0LC1RF_0LG0LC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LD1RD_1LA0RG_0RC1LF_0RG0RC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_16 : ~halts (TM_from_str "1RB0RE_1LC---_0RG0LD_1RE0LG_1LF1RC_1RA1RF_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LG0RD_1LE0RG_1RF1LC_1LA1LF_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_17 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1LE0LE_0RF1RG_0LB1RE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0RC_1RE0RE_0LF1LG_0RB1LE_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_642_18 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1RA1LF_1LC0LF_0RG0LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0RC_1LA1RF_1RC0RF_0LG0RG_1LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_19 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_1RA1LF_1LD1RE_0LC1LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0RC_1LA1RF_1RD1LE_0RC1RG_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_20 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0LD_1RE0LC_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE0RD_1LE0RC_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_21 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1RD_0RC1LA_0LF1LE_1RD0LD_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RG1LD_0LC1RA_0RF1RE_1LD0RD_1LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_22 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LF_1RC0RD_1LD1LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0RD_1RC0RF_1LC0LD_1RD1RG_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_23 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LE1LC_1RF0RC_1RG1RF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0RD_1RE1RC_1LF0LC_1LG1LF_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_642_24 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_1LE1LC_1RF0LG_1RA1RF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA1RD_1RE1RC_1LF0RG_1LA1LF_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
