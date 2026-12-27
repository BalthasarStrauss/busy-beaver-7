(* CTL7D_4608.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4608) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_00 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RF_1LE---_0LA0RF_1RB0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1LF_1RE---_0RA0LF_1LB0RG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_01 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD0RG_1LE1RC_1LF0LE_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD0LG_1RE1LC_1RF0RE_1RA0RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_02 : ~halts (TM_from_str "1RB1LA_1RC1LC_1RD1RE_0LA---_1RB0LF_1RG1LF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_1LD1LE_0RA---_1LB0RF_1LG1RF_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_03 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LE0RD_1LA1RD_1RF0RC_---1RG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RE0LD_1RA1LD_1LF0LC_---1LG_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD---_0LD0LE_1RG0LB_1LF1LD_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD---_0RD0RE_1LG0RB_1RF1RD_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0LC_1RE0RA_1RD1LA_0RG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0RC_1LE0LA_1LD1RA_0LG0RD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_06 : ~halts (TM_from_str "1RB1LD_0LC---_0LC1RD_0RE0RD_1LC1LF_1LG1LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0RC1LD_0LE0LD_1RC1RF_1RG1RA_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_07 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LA1RC_1LC1LE_0LF0LA_---0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RA1LC_1RC1RE_0RF0RA_---0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA---_1RF0LE_1LA1LE_1RG1LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA---_1LF0RE_1RA1RE_1LG1RF_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RG_1LB0LE_---1LA_1RB0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RD1LG_1RB0RE_---1RA_1LB0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1LF_0LD1RE_0RC0RE_1LG1LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1RF_0RD1LE_0LC0LE_1RG1RA_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_11 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RC_1LA1LF_0RF---_0RC0LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LC_1RA1RF_0LF---_0LC0RG_1LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_12 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0LA_1LA0RC_1LG1LF_1RD1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0RA_1RA0LC_1RG1RF_1LD1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_13 : ~halts (TM_from_str "1RB1LF_0RC1RF_0LD0RF_1LE1LA_---0LF_1RC0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_0RD0LF_1RE1RA_---0RF_1LC0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_14 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LA_1RE1RF_0LC1RC_1LE0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1RA_1LE1LF_0RC1LC_1RE0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4608_15 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD---_0RE0LD_1RF1RB_1LA1RE_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD---_0LE0RD_1LF1LB_1RA1LE_1RD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_16 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RD0LB_0RA1RE_1RD0LG_---0LE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_0LD0RB_0LA1LE_1LD0RG_---0RE_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_17 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_0RE1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_0LE1RB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_18 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RB_1LE0LD_0LA0LF_0LD0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1RD0LB_1RE0RD_0RA0RF_0RD0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_19 : ~halts (TM_from_str "1RB1RA_0RC0LC_1RD0RF_1LE1RC_1LB0LE_1RC1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RC_1LD0LF_1RE1LC_1RB0RE_1LC1LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_1LB1LF_1LF---_1LG0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE1RD_1RB1RF_1RF---_1RG0RG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_21 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_0LE0LG_1RF---_0RF1RC_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LA0RD_0RE0RG_1LF---_0LF1LC_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_22 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RD0LC_1RA0RG_1LF1LE_0RG1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LD0RC_1LA0LG_1RF1RE_0LG1LA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_0RE1LF_1LE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_0LE1RF_1RE0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4608_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_1LE1LF_1LE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_1RE1RF_1RE0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
