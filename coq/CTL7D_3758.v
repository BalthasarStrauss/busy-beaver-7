(* CTL7D_3758.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3758) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_00 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD---_1LE0LF_1RG1RA_0LD0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD---_1RE0RF_1LG1LA_0RD0RD_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_01 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RG_1LE0LE_0LF0LD_1RB0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1LG_1RE0RE_0RF0RD_1LB0RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0RA_0LE---_1LG0RF_1RA0LC_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1RD0LA_0RE---_1RG0LF_1LA0RC_0RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_03 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1LE_1LE1RB_1LA1RA_0LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1RE_1RE1LB_1RA1LA_0RG0RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_1LD1RC_0RE0RG_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1RD1LC_0LE0LG_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_05 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RD_1LB0RA_0LB0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD1LD_1RB0LA_0RB0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_06 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LC0LD_1LA0LB_0RA0RF_1RG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RC0RD_1RA0RB_0LA0LF_1LG0RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RF_0RE1LA_0LF---_1LA0LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0LF_0LE1RA_0RF---_1RA0RD_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_08 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_1RD0RE_1LC1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_1LD0LE_1RC1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_09 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LA0RD_1RC0LE_1LD0RG_1RE---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1RA0LD_1LC0RE_1RD0LG_1LE---_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_10 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LE1LD_1LA1LE_1RG1RA_1RB0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RE1RD_1RA1RE_1LG1LA_1LB0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LA---_0RA1LE_0LG1LF_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1RD_1RA---_0LA1RE_0RG1RF_0RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE1LD_1LE0RA_1LA0RB_0LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE1RD_1RE0LA_1RA0LB_0RC0RG_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB0RE_1RB1LE_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB0LE_1LB1RE_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LB_1LE0LG_0RA0LB_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1RB_1RE0RG_0LA0RB_1LF0LA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1RC_0LG1LE_1RC1LA_---0LD_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1LC_0RG1RE_1LC1RA_---0RD_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_16 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LF0RD_1RC1LE_0RB0LG_---1LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RF0LD_1LC1RE_0LB0RG_---1RA_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_17 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RG0LD_1RA1RF_0LA0RC_1LA0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0LG0RD_1LA1LF_0RA0LC_1RA0RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_18 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LE0RD_1RC1LD_---1LF_1LB0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RE0LD_1LC1RD_---1RF_1RB0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_19 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1RE_1LE0LA_---0RB_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1LE_1RE0RA_---0LB_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_20 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0RG_0RA0LA_1LG1LA_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0LG_0LA0RA_1RG1RA_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3758_21 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RD_1RF0LE_1RF0LF_1RC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LD_1LF0RE_1LF0RF_1LC1RA_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_22 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1RF_1LE0LD_1RA1LE_1RG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1LF_1RE0RD_1LA1RE_1LG0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_23 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_1LB1LE_1LF1RA_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_1RB1RE_1RF1LA_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3758_24 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1RE1RG_1RF0LB_1LE0RA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD---_1LE1LG_1LF0RB_1RE0LA_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
