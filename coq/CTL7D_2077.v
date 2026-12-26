(* CTL7D_2077.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2077) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_0LF1LE_1RB0LA_1LB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_0RF1RE_1LB0RA_1RB0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_01 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD0RF_1LA0LE_1LD0RA_1RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD0LF_1RA0RE_1RD0LA_1LG1LB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_02 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD1RF_1LA0LE_1LD0RA_1RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD1LF_1RA0RE_1RD0LA_1LG1LB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1RG_1LE1LA_1RF0LD_0RD0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RD1LG_1RE1RA_1LF0RD_0LD0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LC1LA_1RE0LG_---1LB_0LF0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RC1RA_1LE0RG_---1RB_0RF0LD_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_05 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RD_0RG0LE_1RA0LD_1LF0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LD_0LG0RE_1LA0RD_1RF0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA1LB_0LB0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA1RB_0RB0RD_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_07 : ~halts (TM_from_str "1RB1LE_0LC---_0LG1RD_1LA1RF_1LF0LA_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0RG1LD_1RA1LF_1RF0RA_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_08 : ~halts (TM_from_str "1RB1LE_0LC0LB_0RF1LD_1RA0LA_---0LB_1RF1LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_0LF1RD_1LA0RA_---0RB_1LF1RG_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_09 : ~halts (TM_from_str "1RB1LE_0LC0RB_1RA1LD_1LB0LE_1LF0LA_1LC0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LB_1LA1RD_1RB0RE_1RF0RA_1RC0RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2077_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_1RG1LA_1LD0RA_0LF0RA_1RC1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_1LG1RA_1RD0LA_0RF0LA_1LC1RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_11 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0RD_1LE0LF_0LF0LD_1LA0LB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0LD_1RE0RF_0RF0RD_1RA0RB_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA1LC_0LF0RA_1RG0LE_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LC_1RA1RC_0RF0LA_1LG0RE_0LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_13 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1LF0LG_0RC0LE_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1RF0RG_0LC0RE_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_14 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD1LC_1LA0RC_1LF0LG_---0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD1RC_1RA0LC_1RF0RG_---0RG_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_15 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RF_0LB1LG_0RF1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RG_0LF1RD_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_16 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0LG_0LE0RA_0RB1LF_1LB0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0RG_0RE0LA_0LB1RF_1RB0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_17 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RF_1LE0LG_0RF0LD_1LA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LF_1RE0RG_0LF0RD_1RA0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_18 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RE_0LC0RF_---0LF_1LC1LG_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LE_0RC0LF_---0RF_1RC1RG_1LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_1LA0LA_0LD0RA_0LA1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LD_1RA0RA_0RD0LA_0RA1LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_20 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LF_1LA1RD_0RC1LF_1LD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RF_1RA1LD_0LC1RF_1RD0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_21 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_1LA0LE_1RF0LD_1RA1LF_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_1RA0RE_1LF0RD_1LA1RF_0LE1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_22 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1LC_1LA1LB_1LF0LG_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1RC_1RA1RB_1RF0RG_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_23 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD1LF_1LE0RC_---1LA_0RB0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD1RF_1RE0LC_---1RA_0LB0RG_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2077_24 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LD1RC_1LB0RG_0LF0LG_0LB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1RD1LC_1RB0LG_0RF0RG_0RB1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
