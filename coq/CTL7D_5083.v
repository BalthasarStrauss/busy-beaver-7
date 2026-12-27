(* CTL7D_5083.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5083) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_00 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RE_0LA1LD_1LE0RD_1RD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0LE_0RA1RD_1RE0LD_1LD0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RA_1RC1LE_0LF0RA_1LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD1LA_1LC1RE_0RF0LA_1RD0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RA_1RC1LE_0LF1LD_1RD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD1LA_1LC1RE_0RF1RD_1LD0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_03 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE0LG_0LA---_1LA1RD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE0RG_0RA---_1RA1LD_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_04 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RF_1LE1RB_0LA1LA_1LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LF_1RE1LB_0RA1RA_1RA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_05 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0RF_1LE1RB_0LA1LC_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD0LF_1RE1LB_0RA1RC_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_06 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RF_0LA1RB_1LD1RB_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LF_0RA1LB_1RD1LB_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_07 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RA_1RE0LD_0RF1LE_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LA_1LE0RD_0LF1RE_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RF_1LE---_0LA0LF_1LA0RE_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0LF_1RE---_0RA0RF_1RA0LE_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1RE0LD_0LA1RD_1LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1LE0RD_0RA1LD_1RE0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1RE0LD_1LE1RF_0LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1LE0RD_1RE1LF_0RC0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RF_1LE0RE_0LA0LB_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0LF_1RE0LE_0RA0RB_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_12 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RB_0LE0LG_---0LA_1LD0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0LB_0RE0RG_---0RA_1RD0RG_1RB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_13 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD0RA_1LE0RD_0LA1LG_0RF0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_0LD0LA_1RE0LD_0RA1RG_0LF0RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_14 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LD0RB_1LE1LD_0LA0LC_1RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RD0LB_1RE1RD_0RA0RC_1LC1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5083_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1LF_---0LE_0LA1LE_1LD0RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1RF_---0RE_0RA1RE_1RD0LG_1LE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_16 : ~halts (TM_from_str "1RB1LG_0LC0LE_---1LD_1LA1RE_0RC1RF_0RF1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_---1RD_1RA1LE_0LC1LF_0LF1LD_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_17 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RF1LD_1LA1RD_0LB1LB_1RC---_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_0LF1RD_1RA1LD_0RB1RB_1LC---_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5083_18 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE---_1LF0LD_1RA0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LB_0LA1RD_1RE---_1RF0RD_1LA0RA_1RA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_19 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_1LA1RD_1RB1RF_1RD1LF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_1RA1LD_1LB1LF_1LD1RF_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5083_20 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RB0RD_1RE---_1LF1RB_1LA0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1LB0LD_1LE---_1RF1LB_1RA0RF_0RF0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_21 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB1LA_0RE1RF_1LC0RE_0LA1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RB1RA_0LE1LF_1RC0LE_0RA1LE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_22 : ~halts (TM_from_str "1RB1LG_0LC1RE_---0LD_1LE1LA_1RF1RC_1LC0RE_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_---0RD_1RE1RA_1LF1LC_1RC0LE_0LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_23 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LD1RC_1LA0LE_1RF0RE_0RC---_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_0RD1LC_1RA0RE_1LF0LE_0LC---_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5083_24 : ~halts (TM_from_str "1RB1LG_0LC1RG_---1LD_0LE0RG_1RF1LA_1LG0LB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LG_---1RD_0RE0LG_1LF1RA_1RG0RB_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
