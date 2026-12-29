(* CTL7D_097.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 97) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_04 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_097_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_07 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_08 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_09 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_11 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_14 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_15 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_16 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_17 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_20 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_21 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_097_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0LC_1LE0RF_0LB0RC_1RC1RD_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
