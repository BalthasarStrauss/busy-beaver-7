(* CTL7D_033.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 33) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LA0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LA1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LD0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LD0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_033_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1RG0RE_1LF0RC_1LA---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1LG0LE_1RF0LC_1RA---_0LD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
