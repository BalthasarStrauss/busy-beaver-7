(* CTL7D_5057.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5057) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1LC1RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1RC1LG_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_---0LA_1LA1LC_1RG0LA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_---0RA_1RA1RC_1LG0RA_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1RC0LA_1LA0LA_1RG---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1LC0RA_1RA0RA_1LG---_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LC_0RG1RC_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RC_0LG1LC_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LC_0RG1RC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RC_0LG1LC_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LE_1LA0LD_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RE_1RA0RD_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LE0RF_1LA0LD_0RF0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RE0LF_1RA0RD_0LF0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD0RE_1RF1LE_0LD1LD_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD0LE_1LF1RE_0RD1RD_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1RF_1RF1LE_0LD1LD_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1LF_1LF1RE_0RD1RD_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1RB1LA_1RD0LA_1RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1LB1RA_1LD0RA_1LG1LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0LE_1LD1LA_1RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA0RE_1RD1RA_1LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LF_1LA0RC_0LD0RE_0LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RF_1RA0LC_0RD0LE_0RA0LG_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD---_1LE0RE_1LA0LF_1LE0RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD---_1RE0LE_1RA0RF_1RE0LD_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0LA1LA_1RF0LA_0RD---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0RA1RA_1LF0RA_0LD---_0LF1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0RB1LA_1RF0LA_1RB---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0LB1RA_1LF0RA_1LB---_1LD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_15 : ~halts (TM_from_str "1RB0LE_1RC1LB_0RD1RF_1LE---_0LB0LE_0RB0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_0LD1LF_1RE---_0RB0RE_0LB0LG_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_16 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RG_1RB1LE_1RF1LD_0LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD1LG_1LB1RE_1LF1RD_0RD0LA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5057_17 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RA_1LA1RB_1LF1LE_0LB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0LA_1RA1LB_1RF1RE_0RB0RG_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5057_18 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0LF_0RC0RE_1RD1LA_1LE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0RF_0LC0LE_1LD1RA_1RE0RG_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LF_1LE1LE_1LA0LD_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0RF_1RE1RE_1RA0RD_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1RA_1RE1LE_1RF0LD_0RA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1LA_1LE1RE_1LF0RD_0LA0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RC_---1LA_1LF1LA_0RB1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LC_---1RA_1RF1RA_0LB1RG_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_22 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LA_0LE0RG_1LF1LE_1RC0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RA_0RE0LG_1RF1RE_1LC0RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5057_23 : ~halts (TM_from_str "1RB0LF_0LC0LD_0RF0RD_1LE0RG_0LB0LE_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RD_0LF0LD_1RE0LG_0RB0RE_1LG1LF_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5057_24 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1LD_1RE1LA_0LG1RA_1LA0LE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1RD_1LE1RA_0RG1LA_1RA0RE_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
