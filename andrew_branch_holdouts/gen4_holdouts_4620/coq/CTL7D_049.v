(* CTL7D_049.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 49) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RF0LE_1RF0LA_1RC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LF0RE_1LF0RA_1LC1LG_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RA0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RB0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RC0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RD0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_049_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
