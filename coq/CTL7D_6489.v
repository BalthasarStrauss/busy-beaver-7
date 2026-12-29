(* CTL7D_6489.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6489) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LG0RA_0RG0RD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RG0LA_0LG0LD_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RD_1LB0RG_1LF0LC_0RD1LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LD_1RB0LG_1RF0RC_0LD1RD_1LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_1LE0LA_1LB1LF_1RE1LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LB_1RE0RA_1RB1RF_1LE1RG_0RF1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LE_0RE0RB_0RG0LF_1LE1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RE_0LE0LB_0LG0RF_1RE1RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_04 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LC_1LE0RE_1LF0LE_0RG0LE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RC_1RE0LE_1RF0RE_0LG0RE_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_0RF0LB_1RC0RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_0LF0RB_1LC0LA_0RC1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG1LC_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG1RC_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RB0RC_0RG0RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LB0LC_0LG0LA_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_08 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1LB1LE_1LB0LD_1LD0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1RB1RE_1RB0RD_1RD0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_09 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA0LG_1RB0RF_0RC1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA0RG_1LB0LF_0LC1LB_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_10 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LA0LD_1RD1RE_1RB1LE_0RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RA0RD_1LD1LE_1LB1RE_0LG0RC_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_11 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RA_0LE0RF_1LE0LA_0RG0LB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LA_0RE0LF_1RE0RA_0LG0RB_0RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_12 : ~halts (TM_from_str "1RB0LB_0LC1RE_0LD1LC_0RA1RB_0RF1LD_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0RD1RC_0LA1LB_0LF1RD_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD1LC_0RA1LC_1RF1LA_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD1RC_0LA1RC_1LF1RA_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LC_1LA0RA_1RF1LA_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RC_1RA0LA_1LF1RA_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_15 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RC_0RE1RG_1LF1RF_1LA---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LC_0LE1LG_1RF1LF_1RA---_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_16 : ~halts (TM_from_str "1RB0LC_0LC---_---1RD_0LE0LA_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_---1LD_0RE0RA_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD---_1LE0RB_1LB0LF_0RA1LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RD---_1RE0LB_1RB0RF_0LA1RG_0RE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_18 : ~halts (TM_from_str "1RB0LC_1LC---_0LD1LC_0RE1LC_0RF0LF_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RD1RC_0LE1RC_0LF0RF_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA1RG_1LF0RB_0LB---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LE0RD_1RA1LG_1RF0LB_0RB---_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_20 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1RF1LC_0RB0LA_1LC1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1LE_1LF1RC_0LB0RA_1RC1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_21 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LF_1LE0RA_---0LA_1LC1RD_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RF_1RE0LA_---0RA_1RC1LD_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6489_22 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RD1LC_1RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0LD1RC_1LE1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_23 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_0LA0RD_1LD0LC_1RG1RC_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_0RA0LD_1RD0RC_1LG1LC_0RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6489_24 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RC_1LB0RF_1LD0LB_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LC_1RB0LF_1RD0RB_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
