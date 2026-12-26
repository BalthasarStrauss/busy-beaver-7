(* CTL7D_1592.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1592) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RD0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_0LE1LD_0RA1LC_0LD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD0LF_0RE1RD_0LA1RC_0RD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_0LF0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_0RF0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_0RC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_0LC0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RF_0LE1LD_0RA1LC_1LC0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1LF_0RE1RD_0LA1RC_1RC0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_1LE1RA_1LB---_1LC0LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD0RF_1RE1LA_1RB---_1RC0RE_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD1RA_1LE1RC_0LF0LD_1LA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD1LA_1RE1LC_0RF0RD_1RA0RD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_1LA0RA_0LD0LF_1LE1LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_1RA0LA_0RD0RF_1RE1RF_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_1LA1LD_0RC0LF_1LD0LE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_1RA1RD_0LC0RF_1RD0RE_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RD_0LA---_0LF0LE_1LA1LF_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0LD_0RA---_0RF0RE_1RA1RF_1RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0RE0LF_0RC1RC_0LD0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LA_0LE0RF_0LC1LC_0RD0RC_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LE0LD_1RF1LC_1LG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0RE0RD_1LF1RC_1RG---_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_0LA1LG_1LF0LE_0RB0LD_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD---_0RA1RG_1RF0RE_0LB0RD_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_0RE0LD_1LF1LE_1LA0LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD---_0LE0RD_1RF1RE_1RA0RD_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_15 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD---_1LE1LF_1RF0LD_1RG1LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD---_1RE1RF_1LF0RD_1LG1RG_1RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_16 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_0LG0RF_1RA---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_0RG0LF_1LA---_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_17 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_1LB0RF_1RA---_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_1RB0LF_1LA---_1RC1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_18 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_1LB0RF_1RA---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_1RB0LF_1LA---_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_19 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_1LB1RF_0LA---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_1RB1LF_0RA---_1RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_20 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_1LB1RF_0LA---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_1RB1LF_0RA---_1LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1592_21 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LC0LE_1LB1RF_0LB---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RC0RE_1RB1LF_0RB---_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_22 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LE---_1LF0LE_1RB0LA_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RE---_1RF0RE_1LB0RA_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_23 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0LD_1LE---_1LF0LE_1RB0LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0RD_1RE---_1RF0RE_1LB0RA_1RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1592_24 : ~halts (TM_from_str "1RB1RE_0RC1LA_0LD1RG_0LE0RC_0LF1LD_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_0RD1LG_0RE0LC_0RF1RD_1LG1RC_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
