(* CTL7D_5375.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5375) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_00 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RE1LD_0LB1LC_1RF1RG_1LC1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_1LE1RD_0RB1RC_1LF1LG_1RC1LA_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_01 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LE1LD_0RG0LF_0RC1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RE1RD_0LG0RF_0LC1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_02 : ~halts (TM_from_str "1RB0RC_0RC1RF_0RD1RE_0LE---_1LB0LF_0RG1RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_0LD1LE_0RE---_1RB0RF_0LG1LF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_03 : ~halts (TM_from_str "1RB0RC_1LB1RC_1RA0LD_0RA1LE_0LD1LF_1LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_1LA0RD_0LA1RE_0RD1RF_1RG0LB_---1RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_04 : ~halts (TM_from_str "1RB0RC_1LB1RC_1RA0LD_0RA1LE_0LD1LF_1LG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LC_1LA0RD_0LA1RE_0RD1RF_1RG0LB_---1LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_1LE1LB_1LF0LB_0LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_1RE1RB_1RF0RB_0RG0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RE1LD_0RE0LD_0LF1RA_1RB1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LE1RD_0LE0RD_0RF1LA_1LB1RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG0RD_0LE1LD_1RF0RG_1RA---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0LG0LD_0RE1RD_1LF0LG_1LA---_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_08 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RG_0LF1RE_0RE1LF_1RG0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LG_0RF1LE_0LE1RF_1LG0RA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_09 : ~halts (TM_from_str "1RB0RD_0LC0RC_---1RD_1LE0RF_1RG0LF_0LE1LF_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LC_---1LD_1RE0LF_1LG0RF_0RE1RF_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_10 : ~halts (TM_from_str "1RB0RD_0LC1RA_1RD1LB_1LB1LE_1RF0RG_---1RC_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1LD1RB_1RB1RE_1LF0LG_---1LC_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_11 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LE1RD_1LD0LB_1RF1RD_0RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LG_1RE1LD_1RD0RB_1LF1LD_0LA1LF_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_12 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RF_1LE0LG_1RB1LF_0LE0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LF_1RE0RG_1LB1RF_0RE0RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_13 : ~halts (TM_from_str "1RB0RD_0RC1LA_1RD1RA_0RE0LE_1LF1RG_0LB0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_1LD1LA_0LE0RE_1RF1LG_0RB0RD_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_14 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LF1LF_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RF1RF_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_15 : ~halts (TM_from_str "1RB0RD_1LC0LD_1LF1RB_---0RE_1LB0LC_0RG0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1RF1LB_---0LE_1RB0RC_0LG0RB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5375_16 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1LD_0LE1LD_1LF0LG_1RA1RB_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_---1RD_0RE1RD_1RF0RG_1LA1LB_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5375_17 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1LD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_---1RD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5375_18 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1RD_0LE1LD_1LF0LG_1RF0RA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_---1LD_0RE1RD_1RF0RG_1LF0LA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_19 : ~halts (TM_from_str "1RB0RD_1LC1RE_0RD1LB_---1RA_1LG0RF_1LC1LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0LD1RB_---1LA_1RG0LF_1RC1RE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_20 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD---_1LD0LE_1RF1LE_0RA0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1LD---_1RD0RE_1LF1RE_0LA0RG_1LE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_21 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA---_1RF0LE_1LD0LF_1LE0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA---_1LF0RE_1RD0RF_1RE0LG_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_22 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RA_0RG1RE_1LF1RD_1LC0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1RA1LA_0LG1LE_1RF1LD_1RC0RE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_23 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD0RF_---1LB_0LB1RD_1RG1RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD0LF_---1RB_0RB1LD_1LG1LA_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5375_24 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LE1LD_1LC0LE_1RF1LG_1RA0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_1RE1RD_1RC0RE_1LF1RG_1LA0LF_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
