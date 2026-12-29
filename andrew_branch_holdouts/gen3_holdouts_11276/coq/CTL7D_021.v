(* CTL7D_021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 21) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF0RA_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_021_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0LG0RE_1LF0RC_1LF1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_0RG0LE_1RF0LC_1RF1RC_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
