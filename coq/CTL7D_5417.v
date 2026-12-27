(* CTL7D_5417.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5417) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_00 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD1LC_1RE1LA_1RA1RF_---1RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD1RC_1LE1RA_1LA1LF_---1LG_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_01 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD1LC_---1RE_1LF0LF_1RG1LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD1RC_---1LE_1RF0RF_1LG1RA_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_02 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RA_0LE0LF_---1LB_1LG0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD1LA_0RE0RF_---1RB_1RG0RD_0RA0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_03 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LD1RA_0LA1LE_0LB0LF_1LF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LD_1RD1LA_0RA1RE_0RB0RF_1RF1RG_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_04 : ~halts (TM_from_str "1RB1RC_0RC0RD_1LD1RA_0LA1LE_0LB0LF_1LF1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LD_1RD1LA_0RA1RE_0RB0RF_1RF1RG_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD1LB_0RE1LF_1LD1RE_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD1RB_0LE1RF_1RD1LE_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_06 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LD0RA_1RD1RE_1LF0RG_0LB0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_0RD0LA_1LD1LE_1RF0LG_0RB0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_07 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0LD_1RE0LC_0RA1RG_1LE1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0RD_1LE0RC_0LA1LG_1RE1LD_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_08 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RE1LD_1RE1LF_1LG1RA_---0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1LE1RD_1LE1RF_1RG1LA_---0RC_1LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_09 : ~halts (TM_from_str "1RB1RD_0LC1RF_---0RD_1RE0LB_1LF0RD_0RA0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_---0LD_1LE0RB_1RF0LD_0LA0RG_1RF1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_10 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1LG_---0RE_0RF0LE_1RA0RF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1RG_---0LE_0LF0RE_1LA0LF_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_11 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1LG_---0RE_0RF0LE_1RA0RF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1RG_---0LE_0LF0RE_1LA0LF_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_12 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RC_1LG0RE_1LG0RF_0LD1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD1LC_1RG0LE_1RG0LF_0RD1LE_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_13 : ~halts (TM_from_str "1RB1RD_1LC1LB_---1LD_0LE0RG_1RF1LD_1RD0RA_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_---1RD_0RE0LG_1LF1RD_1LD0LA_1LC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_14 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RF_1RD---_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LF_1LD---_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_15 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RG_1RF0RA_---1LA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LG_1LF0LA_---1RA_1LC1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RG_1RF0RA_---1LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LG_1LF0LA_---1RA_1LE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_17 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LD_1RE0LC_0RA1RG_1RC1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0RD_1LE0RC_0LA1LG_1LC1RE_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_18 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LE_1RA1RE_1LA0LC_1LC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1RE_1LA1LE_1RA0RC_1RC0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_19 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD0LD_1RA0LB_0RF0RB_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RC_1RD0RD_1LA0RB_0LF0LB_1LG---_1LC0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_20 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LC_---1RF_1LG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RC_---1LF_1RG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_21 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_0RA1RD_1RD0LD_0RG1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_0LA1LD_1LD0RD_0LG1LF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_22 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1LA1RD_1RD0RA_0RG1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1RA1LD_1LD0LA_0LG1LF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5417_23 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5417_24 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LE1LD_1LC0LG_0RA1RD_---0RA_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RE1RD_1RC0RG_0LA1LD_---0LA_0RD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
