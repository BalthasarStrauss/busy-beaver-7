(* CTL7D_694.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 694) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_00 : ~halts (TM_from_str "1RB0RF_0RC0LG_1RD1RA_1RE0LE_1RF1LD_1LB---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1LD1LA_1LE0RE_1LF1RD_1RB---_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RG_1RE1LD_1LF1LC_1RB0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD1LG_1LE1RD_1RF1RC_1LB0RE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LG1RG_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RG1LG_0RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_1LG0LD_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_1RG0RD_1RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0RF_1RB0LD_0LG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0LF_1LB0RD_0RG0RD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE1RF_1RB0LD_0LG0LD_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE1LF_1LB0RD_0RG0RD_0RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE1RF_1RB0LD_0LG0LD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE1LF_1LB0RD_0RG0RD_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0LG_1LE0LD_1LA0LC_0RC0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0RG_1RE0RD_1RA0RC_0LC0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_694_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RA_0LE---_1LF0LE_1LA0RG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LA_0RE---_1RF0RE_1RA0LG_0RA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RB_0LE0LA_1RC1LF_0LG1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LB_0RE0RA_1LC1RF_0RG1RE_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD0RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD0RD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LD_1LE0LC_1LG1LF_1LC1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1RD_1RE0RC_1RG1RF_1RC1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_15 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_16 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD---_1RE1LA_1LF1LB_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD---_1LE1RA_1RF1RB_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_17 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LB_1LE0LE_1LG1LF_0LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RB_1RE0RE_1RG1RF_0RE0RA_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_18 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LF_1LD1RE_0RG1LA_1LE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RF_1RD1LE_0LG1RA_1RE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_19 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LF_1LE1RG_---0LA_1LG1LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RF_1RE1LG_---0RA_1RG1RF_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_694_20 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LE1RC_1RA1LD_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD1RE_0RE1LC_1LA1RD_0LG1RF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_694_21 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LE1RC_1RA1LD_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD1RE_0RE1LC_1LA1RD_1LG1RF_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_22 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1LA_1RE---_1LF0LC_1LG0LE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_0RD1RA_1LE---_1RF0RC_1RG0RE_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_23 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1LA_1RE0RG_1LF0LC_1LD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_0RD1RA_1LE0LG_1RF0RC_1RD0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_694_24 : ~halts (TM_from_str "1RB0RF_0RC0RC_0RD0RG_1LE1LE_1LF0LD_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_0LD0LG_1RE1RE_1RF0RD_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
