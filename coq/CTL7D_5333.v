(* CTL7D_5333.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5333) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_00 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RD1LA_1RA0RF_0LC1LE_---1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LD1RA_1LA0LF_0RC1RE_---1LG_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0LB_1LA0LF_0RG1LB_0LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0RB_1RA0RF_0LG1RB_0RE0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD1RD_1LA0LF_0RG1LB_0LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD1LD_1RA0RF_0LG1RB_0RE0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_03 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RD0LD_0RG---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LD0RD_0LG---_1LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_04 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RD0LD_0RG---_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LD0RD_0LG---_1LG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_05 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LB_---0RF_1RG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RB_---0LF_1LG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_06 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LB_---1RF_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RB_---1LF_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_07 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_08 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5333_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1LG0RE_1LG0RF_0LF1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_1RG0LE_1RG0LF_0RF1LE_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RD1RF_0RC---_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LD1LF_0LC---_------") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5333_11 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA1LD_0LC0RF_1RB1RD_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LA1RD_0RC0LF_1LB1LD_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_12 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF1LD_1RA0RG_0RB1RE_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RF1RD_1LA0LG_0LB1LE_1LE0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_14 : ~halts (TM_from_str "1RB1RF_1LB1LC_1RD1RE_1RA0RD_0LB1LE_---0RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_1LD1LE_1LA0LD_0RB1RE_---0LG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_15 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD1RD_1RE1LB_1LF0LC_---0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD1LD_1LE1RB_1RF0RC_---0LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5333_16 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LD_1LE1LD_0RF0LD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0RD_1RE1RD_0LF0RD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_17 : ~halts (TM_from_str "1RB1RF_1RC0RE_0LD1RB_1RE1LC_1LC1LF_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_0RD1LB_1LE1RC_1RC1RF_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_18 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD1LC_1RE1LB_1LF1RE_---0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0RD1RC_1LE1RB_1RF1LE_---0LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_19 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RE1LD_1LC0LB_---1RF_1RA0RE_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0LE1RD_1RC0RB_---1LF_1LA0LE_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_20 : ~halts (TM_from_str "1RB1RG_1LC1LG_0LE1RD_1RB0RB_0LF1LC_0RA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0RE1LD_1LB0LB_0RF1RC_0LA---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_21 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LF0RB_1RE0LG_1RC0RA_1LA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RF0LB_1LE0RG_1LC0LA_1RA0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_22 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LF0RB_1RE1RD_1RC0RA_1LA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RF0LB_1LE1LD_1LC0LA_1RA0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5333_23 : ~halts (TM_from_str "1RB1RG_1RC0LG_1RD0LD_1LE1LD_1RF0LD_---0RA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RG_1LD0RD_1RE1RD_1LF0RD_---0LA_1LF1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5333_24 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_1RF0LE_1LB0LB_---1RE_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LA_1LF0RE_1RB0RB_---1LE_1RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
