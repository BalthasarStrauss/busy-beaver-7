(* CTL7D_320.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 320) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0LG_1LA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD0RG_1LA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RB_0LF0LE_1LD1LG_1LA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_15 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_16 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_17 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_18 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=False *)
Lemma ctld_320_19 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_orig _ (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_20 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_21 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_22 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_23 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=False *)
Lemma ctld_320_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_orig _ (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). vm_cast_no_check (eq_refl true). Qed.
