(* CTL7D_469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_00 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RD1LB_0RE---_1RC1RF_1RG1RA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LD1RB_0LE---_1LC1LF_1LG1LA_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_01 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RE1LD_0LB1LA_0RF0RB_1LC1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LE1RD_0RB1RA_0LF0LB_1RC1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_02 : ~halts (TM_from_str "1RB0LG_0LC0LC_1LD0RD_1RE0LD_1RF0RA_1LA1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RC_1RD0LD_1LE0RD_1LF0LA_1RA1LC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_03 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LA1RD_0LF0RF_1LB1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RA1LD_0RF0LF_1RB1RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_04 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LD_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_05 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_06 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LG_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_07 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG1LB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_08 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_1RG0RD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_1LG0LD_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_09 : ~halts (TM_from_str "1RB0LG_0LC0LE_1RC0RD_1LB1RD_---0LF_1RG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RE_1LC0LD_1RB1LD_---0RF_1LG1LB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_10 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_0RE1LA_0LC1LF_1RE1RF_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_0LE1RA_0RC1RF_1LE1LF_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_11 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LE1LD_1RC1RD_---0LF_1LG0RF_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RE1RD_1LC1LD_---0RF_1RG0LF_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_12 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LE1LD_1RC1RD_1LF0RC_---1LA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RE1RD_1LC1LD_1RF0LC_---1RA_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_469_13 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF0RD_1RE---_0RB1RD_1LG1RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF0LD_1LE---_0LB1LD_1RG1LE_1RA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_14 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE0RD_1RC1RA_0RE0LF_1LG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE0LD_1LC1LA_0LE0RF_1RG---_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_15 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RA1LD_0LE---_1RF1RE_1LG1LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LA1RD_0RE---_1LF1LE_1RG1RE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_16 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RA1LD_0LE---_1RF1RE_1LG1RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LA1RD_0RE---_1LF1LE_1RG1LE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_17 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RE0LD_1LB1LC_0RF1RC_1LD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LE0RD_1RB1RC_0LF1LC_1RD1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_18 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_0LE0LD_0RA0LF_1LC---_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_0RE0RD_0LA0RF_1RC---_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_19 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_0LE0LD_0RB0LF_1LC---_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_0RE0RD_0LB0RF_1RC---_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_20 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RA---_1LB0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_21 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RA---_1LB0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_22 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1LA0LA_0LF1LD_---1RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1LE1RD_1RA0RA_0RF1RD_---1LA_1RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_23 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RD1LA_0RE0LC_1RF0LE_1RA---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LD1RA_0LE0RC_1LF0RE_1LA---_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_469_24 : ~halts (TM_from_str "1RB0LG_0LC0RC_1RF0LD_1RA1LE_1RB1LD_0RA1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_1LF0RD_1LA1RE_1LB1RD_0LA1LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
