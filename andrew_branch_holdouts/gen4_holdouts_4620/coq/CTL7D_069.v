(* CTL7D_069.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 69) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RD0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RD0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RE0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RE1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RE1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_069_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_0LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
