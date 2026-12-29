(* CTL7D_318.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 318) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_00 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_01 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_02 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_04 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_05 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_06 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_07 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_08 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_09 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_10 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_11 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_12 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_318_13 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_16 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_17 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LA0LF_0LE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LA0LF_0LE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_318_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.
