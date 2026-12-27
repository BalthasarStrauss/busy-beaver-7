(* CTL7D_4646.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4646) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_00 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD1RE_0RE1LD_1LA1RF_1RC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD1LE_0LE1RD_1RA1LF_1LC0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_01 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LE1RF_0LA1LE_1RG1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RE1LF_0RA1RE_1LG1LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_02 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RC_1LE0LA_1LA1LF_1LG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LC_1RE0RA_1RA1RF_1RG0RD_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_03 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1LD_1RE1RB_1RF---_0LA0RB_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1RD_1LE1LB_1LF---_0RA0LB_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD---_1LA1LE_0RF0LD_0RA1RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD---_1RA1RE_0LF0RD_0LA1LG_1RG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_05 : ~halts (TM_from_str "1RB1LB_1LC0LA_0LG0LD_0RE1LF_1RF1RE_1RB0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0RG0RD_0LE1RF_1LF1LE_1LB0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1RC1LE_1LG1LF_1LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1LC1RE_1RG1RF_1RA0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_07 : ~halts (TM_from_str "1RB1LC_0LC---_0RF0RD_1LE1RD_0LC1LG_1RC0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0LF0LD_1RE1LD_0RC1RG_1LC0RE_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_08 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0RF_1RC0LE_0LC1LG_1LE1RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_0LD0LF_1LC0RE_0RC1RG_1RE1LF_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1LD_0LC---_1LA0LF_1LE1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0LE1RD_0RC---_1RA0RF_1RE1LG_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_10 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_11 : ~halts (TM_from_str "1RB1LE_0LC0RE_---0RD_0LE0RB_1RF0LG_1RD1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_---0LD_0RE0LB_1LF0RG_1LD1RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA---_1LB0LC_1LG1RF_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_0RA---_1RB0RC_1RG1LF_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF0LA_---0LG_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF0RA_---0RG_0RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RB_1LE1LD_0LF0RC_1LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0LB_1RE1RD_0RF0LC_1RB---_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_15 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD---_0LE0RB_1RF0LG_1RD1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD---_0RE0LB_1LF0RG_1LD1RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4646_16 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1RE1RB_1LA1RD_1LG1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1LE1LB_1RA1LD_1RG1LG_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_17 : ~halts (TM_from_str "1RB1LF_0RC1LB_0LD1RE_1LE1LG_1RC0RA_0LB1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_0RD1LE_1RE1RG_1LC0LA_0RB1RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_18 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LC_---1RE_1RG0LF_0RE1LF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RC_---1LE_1LG0RF_0LE1RF_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_19 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LG1LD_0LE0LA_1RF0RF_0RB1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0RG1RD_0RE0RA_1LF0LF_0LB1RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_20 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0RG_1LE1LD_1LF0LE_1RB0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD0LG_1RE1RD_1RF0RE_1LB0RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_21 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_22 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1LC_1LA0RE_1RF1RE_1LA0LC_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LD1RC_1RA0LE_1LF1LE_1RA0RC_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4646_23 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD1RE_0LD1RC_0RB0RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD1LE_0RD1LC_0LB0LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4646_24 : ~halts (TM_from_str "1RB1LG_1LC1LA_---0LD_0LE0LD_1RE0RF_1LB1RF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_---0RD_0RE0RD_1LE0LF_1RB1LF_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
