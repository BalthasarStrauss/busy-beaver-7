(* CTL7D_319.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 319) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_319_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_319_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_319_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.
