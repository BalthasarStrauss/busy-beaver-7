(* CTL7D_067.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 67) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_067_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RA1LG_1RA1RE_0LA1LB_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_09 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_10 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_11 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_12 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_13 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_14 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_15 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0LG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0RG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_16 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_17 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_18 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_19 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_20 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_21 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_22 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_23 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_067_24 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RD1RC_1LA0RB_0LG0LF_1RD1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1LD1LC_1RA0LB_0RG0RF_1LD1RF_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
