(* CTL7D_247.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 247) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_03 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_05 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_06 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_07 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_08 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_09 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_11 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_13 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_14 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_15 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_16 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_17 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_18 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_19 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_20 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_247_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0LC_1LE0RF_0LB0LB_1RC1RD_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
