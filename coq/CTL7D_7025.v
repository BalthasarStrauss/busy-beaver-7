(* CTL7D_7025.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7025) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_00 : ~halts (TM_from_str "1RB1RC_1LC1RB_1RD1RD_1LF1LE_---0RA_1LG1LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_1LD1LD_1RF1RE_---0LA_1RG1RF_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LC1LD_1RE1RB_1RB0LA_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RC1RD_1LE1LB_1LB0RA_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_02 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LD_1RB1RE_1LC0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RD_1LB1LE_1RC0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_03 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD---_1LG1LE_1RG0RF_1RG0LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD---_1RG1RE_1LG0LF_1LG0RC_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_04 : ~halts (TM_from_str "1RB1RE_0RC0LF_0LD1LD_1LA0LD_0RF0LC_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0RD1RD_1RA0RD_0LF0RC_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_05 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD---_1LE0RD_1RA0LB_1RD0RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RG_0LD---_1RE0LD_1LA0RB_1LD0LB_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_06 : ~halts (TM_from_str "1RB1RF_1LC0LE_---1LD_1LE1RG_1RF1LB_0RA1LB_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_---1RD_1RE1LG_1LF1RB_0LA1RB_0LD0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RG0RD_1RG1LE_1RA1LF_1LD0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LG0LD_1LG1RE_1LA1RF_1RD0RE_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_08 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LE_1RF0LC_1LF1LE_0RG0RD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RE_1LF0RC_1RF1RE_0LG0LD_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_09 : ~halts (TM_from_str "1RB1RF_1RC0RE_0LD---_0LE1LD_0RA1LD_0RA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_0RD---_0RE1RD_0LA1RD_0LA1LG_1LE0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_10 : ~halts (TM_from_str "1RB1RG_0LC0LE_---1LD_1LA0LD_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_---1RD_1RA0RD_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_11 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RC_1LE0LE_1RF1LE_---1RA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1LC_1RE0RE_1LF1RE_---1LA_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7025_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LC_1RA0LC_---1RF_1RC0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RC_1LA0RC_---1LF_1LC0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7025_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1LD_0LE0LB_0RA1LC_0RF1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1RD_0RE0RB_0LA1RC_0LF1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
