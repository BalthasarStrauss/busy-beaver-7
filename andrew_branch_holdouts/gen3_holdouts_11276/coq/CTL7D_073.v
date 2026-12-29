(* CTL7D_073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 73) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG0RE_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG0LE_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG0RE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG0LE_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG0RF_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG0LF_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG0RF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG0LF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG0RG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG0LG_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG0RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG0LG_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RA_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RA_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LC_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RC_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LC_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RC_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LD_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RD_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RD_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LE_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RE_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RE_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LF_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RF_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RG_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1RG_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RA_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LA_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LA_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_20 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RB_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LB_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RB_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LB_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RC_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LC_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_23 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RD_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LD_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_24 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LD_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
