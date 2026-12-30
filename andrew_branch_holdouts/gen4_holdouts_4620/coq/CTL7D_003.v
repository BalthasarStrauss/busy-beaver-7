(* CTL7D_003.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LF0RE_1LF0RC_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RF0LE_1RF0LC_1RA1LG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LF0RE_1LF0RC_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RF0LE_1RF0LC_1RA1LG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RA0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RB0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RC0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RD0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RE0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RE1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_003_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LA---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RA---_0RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
