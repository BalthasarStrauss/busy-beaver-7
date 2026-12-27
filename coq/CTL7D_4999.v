(* CTL7D_4999.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4999) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_00 : ~halts (TM_from_str "1RB1RF_0LC0RA_---1LD_1LE1RD_1RB1LG_1RD1LF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_---1RD_1RE1LD_1LB1RG_1LD1RF_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_01 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LG1LD_0LE0RA_1RF1RC_1RC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RG1RD_0RE0LA_1LF1LC_1LC1LA_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_02 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RD1LC_0RE1RD_1LA1RA_1RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LD1RC_0LE1LD_1RA1LA_1LG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_03 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RD0RC_1LE1RB_1LF0LE_1RA0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LG_1LD0LC_1RE1LB_1RF0RE_1LA0RC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_04 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RG_0LE0LF_1RA1LE_0LD1LF_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD0LG_0RE0RF_1LA1RE_0RD1RF_1LB1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1LD_1LE0LC_1RA0LD_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD1RD_1RE0RC_1LA0RD_1LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_06 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1LF_0LE1LE_1LB1RC_0RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RG_1RD1RF_0RE1RE_1RB1LC_0LA0LB_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_07 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA0LG_1LE1RB_1LF1LC_---0LE_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA0RG_1RE1LB_1RF1RC_---0RE_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_08 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD0RA_1LB0RE_1RC0LF_1RG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD0LA_1RB0LE_1LC0RF_1LG0RE_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_09 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD1LG_1LE0LC_0RA0LC_0RB---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0RD1RG_1RE0RC_0LA0RC_0LB---_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_10 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD0RA_1LE1RG_1RA0LC_1RE1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_0RD0LA_1RE1LG_1LA0RC_1LE1LD_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_11 : ~halts (TM_from_str "1RB1RF_1LC---_0RA1LD_1LE0LF_1LC1LE_1RG1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LA1RD_1RE0RF_1RC1RE_1LG1RD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_12 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_1LC1LC_1RA0LC_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_1RC1RC_1LA0RC_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_13 : ~halts (TM_from_str "1RB1RF_1LC0LB_---1LD_1LE1RD_0RF1LG_0LD0RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_---1RD_1RE1LD_0LF1RG_0RD0LA_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_14 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RA0LD_1RE0RD_1LB0LA_0RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LA0RD_1LE0LD_1RB0RA_0LG---_1LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_15 : ~halts (TM_from_str "1RB1RF_1LC0LC_---0RD_1RF1LE_1LD1LG_1LE0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_---0LD_1LF1RE_1RD1RG_1RE0LA_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_16 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RA1RD_0RG1LB_0LB0RA_1RC1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LA1LD_0LG1RB_0RB0LA_1LC1LB_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_17 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LC_0RE0RA_1LB1RE_1RG1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RC_0LE0LA_1RB1LE_1LG1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_18 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LC_1LE0LA_0RA---_0LG1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RD0RC_1RE0RA_0LA---_0RG1LG_1LF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_19 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1LC_1RE0LD_1RA1RA_0RD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1RC_1LE0RD_1LA1LA_0LD0RA_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_1RE0LG_0RF0LC_1LG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RD0RC_1LE0RG_0LF0RC_1RG---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD1LB_0LE0LC_1LA1LB_1RG0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD1RB_0RE0RC_1RA1RB_1LG0RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_22 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE0LD_1LF0LG_0LB1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_1RE0RD_1RF0RG_0RB1RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4999_23 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE1RG_1RF0LG_0LB1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_1RE1LG_1LF0RG_0RB1RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4999_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RF0LD_0LE0RA_0RC1LG_1RA---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LF0RD_0RE0LA_0LC1RG_1LA---_0RC0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
