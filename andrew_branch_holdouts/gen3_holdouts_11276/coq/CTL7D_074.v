(* CTL7D_074.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 74) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RE_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LE_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LE_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RF_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LF_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LG_0RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_05 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LD_0RF1LA_1RG1RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD---_0LE1RD_0LF1RA_1LG1LG_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_06 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LA_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RA_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_07 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LA_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RA_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LB_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RB_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_09 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LB_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RB_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LC_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RC_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LC_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RC_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LD_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RD_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LE_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RE_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LE_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RE_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LG_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RG_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LG_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RG_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LA_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RA_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LA_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_20 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_21 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LC_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_23 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RD_0RE1LD_0RF1LA_1RG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LD_0LE1RD_0LF1RA_1LG---_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_24 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RD_0RE1LD_0RF1LA_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LD_0LE1RD_0LF1RA_1LG---_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
