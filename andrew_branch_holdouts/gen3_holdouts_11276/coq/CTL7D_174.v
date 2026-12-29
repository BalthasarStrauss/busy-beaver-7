(* CTL7D_174.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 174) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1RB_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1RC_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1RD_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1RE_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1RF_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1RG_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1LA_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1LB_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1LC_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1LD_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1LE_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RF0LE_1RF0LA_1RG1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LF0RE_1LF0RA_1LG1LG_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_174_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
