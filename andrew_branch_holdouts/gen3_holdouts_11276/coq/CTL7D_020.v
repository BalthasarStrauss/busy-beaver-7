(* CTL7D_020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 20) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_020_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
