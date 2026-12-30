(* CTL7D_066.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 66) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0RG_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LC0LG_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
