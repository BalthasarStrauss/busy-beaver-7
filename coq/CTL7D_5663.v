(* CTL7D_5663.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5663) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LF_1LB0RA_0RA1LC_0RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RF_1RB0LA_0LA1RC_0LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LC_0LE0LG_0RF1RA_0RA---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RC_0RE0RG_0LF1LA_0LA---_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_02 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LG0LD_1RE0RF_0RE0LF_1RB---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1RG0RD_1LE0LF_0LE0RF_1LB---_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RC1LD_1LA0RD_0RE1LF_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LC1RD_1RA0LD_0LE1RF_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RD1LA_1LE0RC_1LF1LC_---0LG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LD1RA_1RE0LC_1RF1RC_---0RG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1LD_0RA---_1LA0LG_0RB1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA1RD_0LA---_1RA0RG_0LB1LG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5663_06 : ~halts (TM_from_str "1RB0LE_1RC0LD_0LD0RF_1RA1LE_0LG0LA_0RC---_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_0RD0LF_1LA1RE_0RG0RA_0LC---_1RF0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RE_0RB1LA_1LF---_0RD1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LE_0LB1RA_1RF---_0LD1RG_0RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_0RB0LE_0LA0LC_0RG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LF_0LB0RE_0RA0RC_0LG1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD1LB_1LE1RD_1LC1LF_0LG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD1RB_1RE1LD_1RC1RF_0RG1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_0LF1LE_---0RC_0RG1LF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_0RF1RE_---0LC_0LG1RF_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RB_1LD1LA_1LF0LA_0RC1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LB_1RD1RA_1RF0RA_0LC1RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_12 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LG_0LD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RG_0RD0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_13 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1RC_0RB1LE_0LA0LD_0RB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD1LC_0LB1RE_0RA0RD_0LB1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_14 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LD0LE_1LB1RA_1RB1LA_0RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1RD0RE_1RB1LA_1LB1RA_0LG1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_15 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD---_1RE0RE_0RA1LA_0LD1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD---_1LE0LE_0LA1RA_0RD1RG_0RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_16 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1LC_0LE0RB_1LA1LC_---1LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1RC_0RE0LB_1RA1RC_---1RG_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE1LD_0RB1LA_---1LF_1LG0LC_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LE1RD_0LB1RA_---1RF_1RG0RC_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE0LD_0RD1LA_1RA1RA_0RF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE0RD_0LD1RA_1LA1LA_0LF1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC0LD_1LA0RG_1RB1RD_0LC1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LC0RD_1RA0LG_1LB1LD_0RC1LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_20 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LC1RD_1RE0RD_0RB0RF_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RC1LD_1LE0LD_0LB0LF_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_21 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE0RE_0RB0LG_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE0LE_0LB0RG_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_22 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RD_1RE0LB_1LF1RG_0RC1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LD_1LE0RB_1RF1LG_0LC1RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_23 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0RA_1LE0LD_1RA0LA_0LD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0LA_1RE0RD_1LA0RA_0RD0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5663_24 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RB_1LF1LE_---1LF_0LA1LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD0LB_1RF1RE_---1RF_0RA1RC_1LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
