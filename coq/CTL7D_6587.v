(* CTL7D_6587.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6587) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RE0LD_0LE0LE_0RF1RG_1LG1RE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LE0RD_0RE0RE_0LF1LG_1RG1LE_1RC0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_01 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RB_0RG0LF_0RC0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LB_0LG0RF_0LC0RB_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LB_0RF0LD_0LG1RA_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RB_0LF0RD_0RG1LA_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LE_0RE0RB_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RE_0LE0LB_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_04 : ~halts (TM_from_str "1RB---_0RC1RB_0RD1RB_1LE0LA_0LF0LD_0LG0LB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0LD1LB_1RE0RA_0RF0RD_0RG0RB_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_05 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LG_1LE0RB_1RD0LF_1RA0LC_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RG_1RE0LB_1LD0RF_1LA0RC_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_1RE1LF_0RG0LD_1LB0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_1LE1RF_0LG0RD_1RB0RF_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_07 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RF_0LE0RG_1RA1LD_1RC1RA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD1LF_0RE0LG_1LA1RD_1LC1LA_1LD1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0LB_1RE0RB_1RF0RG_1LG0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RD0RB_1LE0LB_1LF0LG_1RG0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LA0LC_1LF0RB_0LB0LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE0RD_1RA0RC_1RF0LB_0RB0RG_1LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE1LG_1RC1LE_1RB1RC_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_0RE1RG_1LC1RE_1LB1LC_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG0RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG0LA_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_12 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1RE_1LB1LD_1LF1RE_0RA0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD1LE_1RB1RD_1RF1LE_0LA0LG_0RA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_13 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RG_1RE0LD_0RF0RC_0LC1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LG_1LE0RD_0LF0LC_0RC1LA_1RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF0LE_1LC1LC_0RG0RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF0RE_1RC1RC_0LG0LA_0RC1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RA1LC_0LE0RF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LA1RC_0RE0LF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RF_---0LE_1RA0LB_1LE0RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LF_---0RE_1LA0RB_1RE0LG_0LB1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_17 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LE_0RA1LC_1RF0RA_0LG1LD_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RE_0LA1RC_1LF0LA_0RG1RD_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE1RE_0LF0RD_1RB0LE_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE1LE_0RF0LD_1LB0RE_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_19 : ~halts (TM_from_str "1RB0LA_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_20 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LC_0RG1RE_1RA1LE_0RD0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LD1RC_0LG1LE_1LA1RE_0LD0LA_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_21 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RE0LD_1LC1RD_0RG1RA_1RE1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LE0RD_1RC1LD_0LG1LA_1LE1RA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_22 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RE0LD_1LC1RD_0RG1RA_1RE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LE0RD_1RC1LD_0LG1LA_1LE1RA_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6587_23 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LC0LD_0LE1RC_0RF1RA_1RD---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RC0RD_0RE1LC_0LF1LA_1LD---_1LE1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6587_24 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD---_1RE0RG_1LA1LD_0LA0LA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD---_1LE0LG_1RA1RD_0RA0RA_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
