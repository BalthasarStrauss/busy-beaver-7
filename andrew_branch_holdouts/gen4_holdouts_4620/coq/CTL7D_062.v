(* CTL7D_062.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 62) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0RG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0LG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RC0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_062_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_1RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
