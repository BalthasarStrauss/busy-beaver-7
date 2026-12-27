(* CTL7D_5310.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5310) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_00 : ~halts (TM_from_str "1RB---_1LC1LF_0LG0LD_1RE0RD_1RF0RE_1LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RG0RD_1LE0LD_1LF0LE_1RB1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_01 : ~halts (TM_from_str "1RB---_1LC1LF_1RB0LD_0RE0LC_1LB---_1RD1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LB0RD_0LE0RC_1RB---_1LD1LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_02 : ~halts (TM_from_str "1RB---_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_03 : ~halts (TM_from_str "1RB---_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RG_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_04 : ~halts (TM_from_str "1RB---_1LC1LG_0LC1RD_1RE0RD_0RB0RF_0RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RC1LD_1LE0LD_0LB0LF_0LG0LE_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_05 : ~halts (TM_from_str "1RB---_1LC1LG_0LE0RD_---0RB_1RF0LF_0RG0LD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RE0LD_---0LB_1LF0RF_0LG0RD_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_06 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_0RD1LE_1LB0LC_1RB1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0LF0RD_0LD1RE_1RB0RC_1LB1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_07 : ~halts (TM_from_str "1RB---_1LC1LG_1LD0LB_0RE1RD_1LF1RE_1LC0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RD0RB_0LE1LD_1RF1LE_1RC0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_08 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_1RE0LF_0RD1LB_0LD1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_---1RD_1LE0RF_0LD1RB_0RD1RG_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_09 : ~halts (TM_from_str "1RB---_1LC1RB_---1LD_1RE0LF_0RD1LB_0LD1LG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_---1RD_1LE0RF_0LD1RB_0RD1RG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5310_10 : ~halts (TM_from_str "1RB---_1LC1RB_0LG0LD_1RE1LD_1RF0LC_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RG0RD_1LE1RD_1LF0RC_0LB0LF_0RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_11 : ~halts (TM_from_str "1RB---_1LC1RB_1LF0LD_1RE1LD_0RC0RB_1RB0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF0RD_1LE1RD_0LC0LB_1LB0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_12 : ~halts (TM_from_str "1RB---_1LC1RB_1LF0LD_1RE1LD_0RC0RB_1RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RF0RD_1LE1RD_0LC0LB_1LB0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_13 : ~halts (TM_from_str "1RB---_1LC1RC_1LG0LD_1LE1RC_1LF---_0LC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RG0RD_1RE1LC_1RF---_0RC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_14 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LF_1RF1RA_1RE0RB_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RF_1LF1LA_1LE0LB_------") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_15 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LF_1RF1RG_1RE0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RF_1LF1LG_1LE0LB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_16 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1RD_0RB1LE_---0LF_1RD0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1LD_0LB1RE_---0RF_1LD0RD_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_17 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1RD_0RB0LE_---0RC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF1LD_0LB0RE_---0LC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_18 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1RD_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RF1LD_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_19 : ~halts (TM_from_str "1RB---_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_20 : ~halts (TM_from_str "1RB---_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_21 : ~halts (TM_from_str "1RB---_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_22 : ~halts (TM_from_str "1RB---_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_23 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1LD_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF1RD_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5310_24 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1RD_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF1LD_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
