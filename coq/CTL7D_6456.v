(* CTL7D_6456.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6456) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_00 : ~halts (TM_from_str "1RB1LD_1LC1LA_0LF1RA_1LG1RE_0RB0RE_0LC1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0RF1LA_1RG1LE_0LB0LE_0RC1RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_01 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA0RF_0RF0LE_1RA0LG_0LE1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1RA0LF_0LF0RE_1LA0RG_0RE1LC_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RE_1LE0LD_1LA0LF_1LD1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD0LE_1RE0RD_1RA0RF_1RD1RG_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1LF_1LG0RE_1RD0RC_0LD---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1RF_1RG0LE_1LD0LC_0RD---_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1LF_1LA---_1RF1RE_1LB0LA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1RF_1RA---_1LF1LE_1RB0RA_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_05 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LC0LD_0LD1RA_0RF0RE_1RG0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RC0RD_0RD1LA_0LF0LE_1LG0RC_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_06 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA---_0RE0RD_1RC0LG_1RG0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA---_0LE0LD_1LC0RG_1LG0LG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE1LG_1RF1LB_0RF0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE1RG_1LF1RB_0LF0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_08 : ~halts (TM_from_str "1RB1LF_1RC0LA_1LD0RB_---1LE_1RB0RA_0RB0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1RD0LB_---1RE_1LB0LA_0LB0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_09 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RG_0LD1RA_0RB1RF_0LA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LG_0RD1LA_0LB1LF_0RA---_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_10 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LA_1LE1RD_1LF1LC_1RC---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RA_1RE1LD_1RF1RC_1LC---_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RF0LD_1LE1LA_1RB1LB_1RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LF0RD_1RE1RA_1LB1RB_1LB0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_12 : ~halts (TM_from_str "1RB1LG_1LC1LG_1LA1RD_0LD1RE_0RF0RE_1LD1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1RA1LD_0RD1LE_0LF0LE_1RD1RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LF0LD_1LE---_1LA0RA_1RE0RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RF0RD_1RE---_1RA0LA_1LE0LA_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_14 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LA1LD_1LC0LC_1LG1RF_---0RE_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RA1RD_1RC0RC_1RG1LF_---0LE_1RG1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_15 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1LC_0LE1RG_0RF0LC_0RA---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_1RD1RC_0RE1LG_0LF0RC_0LA---_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_16 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LB0RD_---1RC_1LF1LE_0RA1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RB0LD_---1LC_1RF1RE_0LA1RG_0LC0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_17 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF0RF_0LG1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF0LF_0RG1RA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_18 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LD_1LA1LC_1LG1RF_---0RE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RD_1RA1RC_1RG1LF_---0LE_0LB0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_19 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LD1LC_1LA0LE_0LF0RA_---1LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RD1RC_1RA0RE_0RF0LA_---1RG_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_20 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD0LD_1LA1LF_1LD0RE_---1LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD0RD_1RA1RF_1RD0LE_---1RG_1RB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6456_21 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD1LF_0RB0LE_0LF0LD_0RA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD1RF_0LB0RE_0RF0RD_0LA0RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_22 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_0LG1LE_0LF0LF_0RB1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD0LA_0RG1RE_0RF0RF_0LB1RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_1LF0LA_0RD0LG_1LG---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LE_1RF0RA_0LD0RG_1RG---_1RG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6456_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LF_1LD1LE_1LF0LA_1LG1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RF_1RD1RE_1RF0RA_1RG1RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
