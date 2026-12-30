(* CTL7D_072.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 72) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LE0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LE1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_1RG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_1LG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RA_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RA_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RA_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RA_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RB_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RB_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RB_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_072_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC0RB_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
