(* CTL7D_066.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 66) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_15 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_16 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_17 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1RG_1RA1RE_0LA1LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_20 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_21 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_22 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_066_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_066_24 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
