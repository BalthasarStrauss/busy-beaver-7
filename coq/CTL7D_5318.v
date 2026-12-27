(* CTL7D_5318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RA_0RE0LF_1LE1RF_1RC0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1LD1LA_0LE0RF_1RE1LF_1LC0RG_1LF0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_01 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RD_1RE0LE_1RF1LG_1LB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LD_1LE0RE_1LF1RG_1RB0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_02 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LB_1RE0RF_1LC0RD_1LF0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RB_1LE0LF_1RC0LD_1RF0LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_03 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LG_1LE0RD_0RF0LB_---0RC_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RG_1RE0LD_0LF0RB_---0LC_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_04 : ~halts (TM_from_str "1RB---_0LC---_0RC1RD_1LE1RF_0LC1LF_1LG0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC---_0LC1LD_1RE1LF_0RC1RF_1RG0LD_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_05 : ~halts (TM_from_str "1RB---_0LC---_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC---_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_06 : ~halts (TM_from_str "1RB---_0LC---_1LE0RD_1RC0RF_1RG0LF_1LG1LB_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC---_1RE0LD_1LC0LF_1LG0RF_1RG1RB_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_07 : ~halts (TM_from_str "1RB---_0LC---_1RD0RD_1LE0RC_1RF1LC_0LG1LF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC---_1LD0LD_1RE0LC_1LF1RC_0RG1RF_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_08 : ~halts (TM_from_str "1RB---_0LC---_1RE0LD_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC---_1LE0RD_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_09 : ~halts (TM_from_str "1RB---_0LC---_1RG1RD_1LE0LB_0LE1LF_1LB0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC---_1LG1LD_1RE0RB_0RE1RF_1RB0RF_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_10 : ~halts (TM_from_str "1RB---_0LC0LB_1RC1LD_1LB0LE_1RD1RF_0RG---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LC1RD_1RB0RE_1LD1LF_0LG---_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_11 : ~halts (TM_from_str "1RB---_0LC0LB_1RC1LD_1LB0LE_1RD1RF_0RG---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LC1RD_1RB0RE_1LD1LF_0LG---_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_12 : ~halts (TM_from_str "1RB---_0LC0LB_1RC1LD_1LB0LE_1RD1RF_0RG---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LC1RD_1RB0RE_1LD1LF_0LG---_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5318_13 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0LD_1LB0RE_1RF---_0RG1RE_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LE0RD_1RB0LE_1LF---_0LG1LE_1RB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_14 : ~halts (TM_from_str "1RB---_0LC0LE_1LF0LD_1LE1RC_1LB---_1RG0RF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RF0RD_1RE1LC_1RB---_1LG0LF_1RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_15 : ~halts (TM_from_str "1RB---_0LC0LE_1RC0RD_1LB1RD_---0LF_0LG0RG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1LC0LD_1RB1LD_---0RF_0RG0LG_1RB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_16 : ~halts (TM_from_str "1RB---_0LC0LF_1LB1LD_1RD1RE_1LC0RE_0LG0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RB1RD_1LD1LE_1RC0LE_0RG0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_17 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1LB0RC_1RD0LE_0RD1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1RB0LC_1LD0RE_0LD1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_18 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_19 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_20 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_21 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_22 : ~halts (TM_from_str "1RB---_0LC0LF_1RG1RD_1LE0RE_1RC1LF_1RD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LG1LD_1RE0LE_1LC1RF_1LD0RB_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5318_23 : ~halts (TM_from_str "1RB---_0LC0RC_0LD1LB_1RE0LE_0RF0LC_1RG0RA_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0RD1RB_1LE0RE_0LF0RC_1LG0LA_1LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5318_24 : ~halts (TM_from_str "1RB---_0LC0RC_1RD1LC_1RG1LE_---0LF_0RB0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LD1RC_1LG1RE_---0RF_0LB0RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
