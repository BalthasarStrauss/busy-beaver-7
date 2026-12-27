(* CTL7D_5325.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5325) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5325_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_0LG0LC_1RF0RB_0RB0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LE_0RG0RC_1LF0LB_0LB0LG_0LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_01 : ~halts (TM_from_str "1RB---_1RC0LE_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RC_1LE0LF_0RB0LB_---1LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LC_1RE0RF_0LB0RB_---1RG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_03 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB0RC_0LE1RB_1LF0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LF_1RB0LC_0RE1LB_1RF0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RE_1RE---_1LF0RC_0LG1LE_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LE_1LE---_1RF0LC_0RG1RE_0RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_05 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_0RE0LB_1LF1RA_1LG1LD_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LA_0LE0RB_1RF1LA_1RG1RD_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_1LE1LG_---1LF_1LC0LB_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LE_1RE1RG_---1RF_1RC0RB_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RD_1LB0LE_1LF1RD_1LG---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LD_1RB0RE_1RF1LD_1RG---_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_08 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RC_1LE1RC_1LF1LD_0LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LC_1RE1LC_1RF1RD_0RG0RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5325_09 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0RF1LE_0LG1LA_1RC1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LB_0LF1RE_0RG1RA_1LC1LD_1LD0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_10 : ~halts (TM_from_str "1RB---_1RC0RD_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_11 : ~halts (TM_from_str "1RB---_1RC0RD_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_12 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LD_1RF1LE_1LD0LC_---1RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RD_1LF1RE_1RD0RC_---1LG_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RF_1LE---_0LE1RB_1LF0RB_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LF_1RE---_0RE1LB_1RF0LB_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_14 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RF_1LE0LB_1RF0LG_1LD1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LF_1RE0RB_1LF0RG_1RD1LF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_15 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RF_1LE0LB_1RF0LG_1LD1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LF_1RE0RB_1LF0RG_1RD1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_16 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LB1LE_1LG0LF_1LB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RB1RE_1RG0RF_1RB0RD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_17 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LB1LE_1LG0LF_1LB0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RB1RE_1RG0RF_1RB0RD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_18 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE1LD_1RF0LG_---1LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_1RE1RD_1LF0RG_---1RE_1RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_19 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0LC_1LE1RF_0RG0LB_0RE0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0RC_1RE1LF_0LG0RB_0LE0LB_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5325_20 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0RE_1LG0LE_0LE1RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0LE_1RG0RE_0RE1LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5325_21 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LE_1RE0LF_1LC0RD_0RC0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RE_1LE0RF_1RC0LD_0LC0RB_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5325_22 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LC1RG_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_23 : ~halts (TM_from_str "1RB---_1RC1RB_1RD1RA_1LE0RA_0LG0LF_0LB1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD1LA_1RE0LA_0RG0RF_0RB1RG_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5325_24 : ~halts (TM_from_str "1RB---_1RC1RD_1LD---_1LE0RB_0LF1LD_0LG0RD_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD---_1RE0LB_0RF1RD_0RG0LD_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
