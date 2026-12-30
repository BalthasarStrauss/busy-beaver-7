(* CTL7D_023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 23) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LE0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LE1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LE1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_0RG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_0LG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_1RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_1RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_1RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LG0RE_1LF0RC_1LA---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RG0LE_1RF0LC_1RA---_1RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
