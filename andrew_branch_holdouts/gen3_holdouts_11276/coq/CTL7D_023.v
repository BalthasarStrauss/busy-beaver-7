(* CTL7D_023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 23) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_00 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG0LE_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG0LE_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_02 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG0LG_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_03 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG0LG_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RA_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_05 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RA_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RB_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_07 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RB_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RC_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_09 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RC_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_10 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RD_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_11 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RD_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RE_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_13 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RE_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_14 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RG_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_15 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1RG_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_16 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LA_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_17 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LA_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LB_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_19 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LB_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_20 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LC_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_21 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LC_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_22 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LD_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_23 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LD_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_023_24 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_1LF0RE_1LF0RC_1LG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_1RB1LA_1RF0LE_1RF0LC_1RG1LE_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
