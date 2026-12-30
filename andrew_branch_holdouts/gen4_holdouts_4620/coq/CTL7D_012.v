(* CTL7D_012.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 12) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RF0RE_1LF0RC_1LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LF0LE_1RF0LC_1RA1RG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_012_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0LG0LE_1RF0LC_1RA---_0RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
