(* CTL7D_317.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_317_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_15 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_16 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_17 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_18 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_19 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_317_20 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_317_21 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_317_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_317_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_317_24 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.
