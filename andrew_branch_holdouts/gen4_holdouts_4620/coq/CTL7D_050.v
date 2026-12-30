(* CTL7D_050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 50) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RE0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RE0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RE1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RE1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RF0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RG0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LA0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LB0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LC0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_050_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RC---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LC---_0LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
