(* CTL7D_039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 39) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC0LG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC0LG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1RE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LF0LE_1RF0LA_1RC1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RF0RE_1LF0RA_1LC1LG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LG0LE_1RF0LA_1RC---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RG0RE_1LF0RA_1LC---_0RA0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_039_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0LG0LE_1RF0LA_1RC---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0RG0RE_1LF0RA_1LC---_0RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
