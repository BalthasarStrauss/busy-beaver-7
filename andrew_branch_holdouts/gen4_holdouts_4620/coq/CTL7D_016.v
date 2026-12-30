(* CTL7D_016.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 16) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RB0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RB1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RF0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RF0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RF1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_016_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_1RG0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
