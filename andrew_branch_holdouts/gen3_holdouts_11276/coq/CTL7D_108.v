(* CTL7D_108.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 108) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_01 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_02 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_09 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_10 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_11 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_12 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_13 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1RG_1LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_14 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_108_15 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RC_0LC0LF_0LE1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_16 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_17 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_18 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_19 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_20 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_21 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_22 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_23 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_108_24 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_0LG0LF_1RA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_0RG0RF_1LA1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
