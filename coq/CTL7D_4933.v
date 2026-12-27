(* CTL7D_4933.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4933) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_00 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LD1RE_1LB0LA_1RG0RA_1RA0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_1RD1LE_1RB0RA_1LG0LA_1LA0RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1LC_0RE1RD_1LA1RE_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD1RC_0LE1LD_1RA1LE_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_02 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RF_1LE0LE_0LA1LD_0RE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LF_1RE0RE_0RA1RD_0LE0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_03 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LD1LE_0LA1LE_1LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RD1RE_0RA1RE_1RG0LC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_04 : ~halts (TM_from_str "1RB1LF_0RC1RF_1RD0LF_1RE1RG_1LF0RA_1RE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1LD0RF_1LE1LG_1RF0LA_1LE0RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_05 : ~halts (TM_from_str "1RB1LF_1LC---_0RA1RD_1RC0LE_1LC1LE_0RG1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LA1LD_1LC0RE_1RC1RE_0LG1LG_0LD1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE1LD_1LB1RG_1RF0LB_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE1RD_1RB1LG_1LF0RB_0LG1LB_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_0RA1RD_0LG0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_0LA1LD_0RG0LA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE0LF_0RA1RD_1RB1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_1LE0RF_0LA1LD_1LB1RG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB0RE_1RB1LE_1LG---_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB0LE_1LB1RE_1RG---_1RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RB1RD_1RC1RE_0LF0LG_1LD1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LB1LD_1LC1LE_0RF0RG_1RD1RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LC_1LE1RD_1LG1LA_0LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LD0RC_1RE1LD_1RG1RA_0RA0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF1LA_0RG1RE_0RB1RA_0LC0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LF1RA_0LG1LE_0LB1LA_0RC0RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LG1LD_1LA---_1LD1RB_0LC0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RG1RD_1RA---_1RD1LB_0RC0RF_1LG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_14 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1LE0LF_0RD1RD_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1RE0RF_0LD1LD_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_15 : ~halts (TM_from_str "1RB1LF_1LC0RG_---0LD_1RE0LF_0RE0LA_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_---0RD_1LE0RF_0LE0RA_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_16 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LE0LD_1RC1RC_---0LF_1LA1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RE0RD_1LC1LC_---0RF_1RA1RB_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_17 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LA1RD_---1RB_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RA1LD_---1LB_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_18 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LF1RD_---0RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RF1LD_---0LG_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_19 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LF1RD_---0RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RF1LD_---0LG_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_20 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LF1RD_---1RB_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RF1LD_---1LB_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_21 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LD_1LA0RE_0RC1RC_1LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RD_1RA0LE_0LC1LC_1RD1RG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4933_22 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LD_1LA0RE_0RC1RC_1LD1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RD_1RA0LE_0LC1LC_1RD1RG_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_23 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LG0LD_1LA1LD_0RA1RE_1RC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RG0RD_1RA1RD_0LA1LE_1LC0RC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4933_24 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RG1LD_0LE0LA_1RF0LE_0LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LG1RD_0RE0RA_1LF0RE_0RG0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
