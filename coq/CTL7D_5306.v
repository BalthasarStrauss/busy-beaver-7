(* CTL7D_5306.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5306) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_00 : ~halts (TM_from_str "1RB---_1LB0RC_0LD1RD_0RE1RB_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0RD1LD_0LE1LB_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_01 : ~halts (TM_from_str "1RB---_1LB0RC_1LF1RD_0RE1RB_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1RF1LD_0LE1LB_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_02 : ~halts (TM_from_str "1RB---_1LB0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_03 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_04 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LE_---1RE_0RG0LF_0RD1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RE_---1LE_0LG0RF_0LD1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_05 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0RD_0RE0RC_0RF0RB_1LG---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD0LD_0LE0LC_0LF0LB_1RG---_0RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_06 : ~halts (TM_from_str "1RB---_1LB1LC_1RD1RE_1RB1RD_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1LD1LE_1LB1LD_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_07 : ~halts (TM_from_str "1RB---_1LB1RC_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_08 : ~halts (TM_from_str "1RB---_1LC---_0LC1LD_1LE0LD_1RF---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_0RC1RD_1RE0RD_1LF---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_09 : ~halts (TM_from_str "1RB---_1LC---_0LD0LB_1LE0LG_1RF0RE_1LD1RD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_0RD0RB_1RE0RG_1LF0LE_1RD1LD_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_10 : ~halts (TM_from_str "1RB---_1LC---_1LF1LD_1RE1RG_0RB0LF_1RC0LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1RF1RD_1LE1LG_0LB0RF_1LC0RE_0LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5306_11 : ~halts (TM_from_str "1RB---_1LC---_1RE0LD_1LC0RE_1RD0LF_0RC0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC---_1LE0RD_1RC0LE_1LD0RF_0LC0RG_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5306_12 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0LC_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD0RC_1LE---_0LE0LF_1RG0RC_0RG1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5306_13 : ~halts (TM_from_str "1RB---_1LC0LB_0LD0RB_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD0LB_1LE---_0LE0LF_1RG0RC_0RG1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_14 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1RB_1RE---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1LB_1LE---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_15 : ~halts (TM_from_str "1RB---_1LC0LB_0LF1RD_1LE0LC_0LE1LB_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RF1LD_1RE0RC_0RE1RB_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_16 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0RB_0RE0LB_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0LB_0LE0RB_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_17 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LC_1RE---_1LB1RF_1RG0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RC_1LE---_1RB1LF_1LG0LG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_18 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1RD_0LE0RE_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD1LD_0RE0LE_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_19 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1RD_0LE0RE_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD1LD_0RE0LE_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_20 : ~halts (TM_from_str "1RB---_1LC0LB_1LF0LD_1LE0RF_0RD---_0RG1LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RF0RD_1RE0LF_0LD---_0LG1RB_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_21 : ~halts (TM_from_str "1RB---_1LC0LB_1LG1RD_0RD0RE_1LF0LC_0LF1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RG1LD_0LD0LE_1RF0RC_0RF1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_22 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_0RG1RE_1LE0RF_0LD1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_0LG1LE_1RE0LF_0RD1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_23 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LC1RE_0RG1LF_0RD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_0RC1LE_0LG1RF_0LD1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5306_24 : ~halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0LC1RE_0RG1RF_0RD1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD1RB_0RC1LE_0LG1LF_0LD1RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
