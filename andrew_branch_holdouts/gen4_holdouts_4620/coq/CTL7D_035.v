(* CTL7D_035.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 35) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RA1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RD0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RD0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RD0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_1RD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
