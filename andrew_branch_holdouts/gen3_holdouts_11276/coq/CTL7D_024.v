(* CTL7D_024.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 24) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LE_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LF_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LF_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LG_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LG_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_024_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
