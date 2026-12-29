(* CTL7D_075.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 75) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RE_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LE_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RE_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LE_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LF_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LG_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LG_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LA_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RA_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LB_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RB_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LB_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RB_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LC_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RC_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LC_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RC_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LD_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RD_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LD_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RD_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LF_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RF_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LF_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RF_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LG_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RG_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LG_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RG_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RA_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LA_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RA_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LA_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RB_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LB_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_20 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RB_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LB_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RC_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LC_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RC_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LC_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_23 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RD_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LD_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_24 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RD_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LD_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
