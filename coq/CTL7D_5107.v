(* CTL7D_5107.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5107) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1RA0LE_1LB0RF_0RG0RC_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1LA0RE_1RB0LF_0LG0LC_0LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_01 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_1LE0RE_0LB0RC_0LD0RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_1RE0LE_0RB0LC_0RD0LG_1RA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_02 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_0LE0RG_0LB1LF_1LE0LE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LD1LC_0RE0LG_0RB1RF_1RE0RE_0RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_03 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LD_1LE0RE_0LF1LA_0RB0RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RG1RD_1RE0LE_0RF1RA_0LB0LD_1LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_04 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1LD_1LE0RE_1LF1LA_0LG1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LE1RD_1RE0LE_1RF1RA_0RG1RF_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1LD_0RE0RC_1RF0LC_1RG1RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE1RD_0LE0LC_1LF0RC_1LG1LE_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_06 : ~halts (TM_from_str "1RB---_1LC0RD_1RC1LD_1LE0RE_1LF1LA_0LG1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LC1RD_1RE0LE_1RF1RA_0RG1RF_1LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_07 : ~halts (TM_from_str "1RB---_1LC0RE_0RE1RD_0RC1RC_1RF1RB_1LG1RF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LE1LD_0LC1LC_1LF1LB_1RG1LF_0RA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_0LE1LE_1LB1LE_1RB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_0RE1RE_1RB1RE_1LB0LG_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_1RE1LA_0LC0LF_0RD1LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF1RD_1LE1RA_0RC0RF_0LD1RE_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1LD_1LB1LA_1LG0RF_1LD0RB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE1RD_1RB1RA_1RG0LF_1RD0LB_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_11 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1RC0LG_0RE1RF_1LC1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_1LC0RG_0LE1LF_1RC1LE_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_12 : ~halts (TM_from_str "1RB---_1LC1RC_1RF0LD_1RE0LG_0LE1LC_0RG0RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LF0RD_1LE0RG_0RE1RC_0LG0LA_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_13 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1LF_0RE0RB_0LG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1RF_0LE0LB_0RG0RF_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1LF_0RE0RB_1LG0LF_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1RF_0LE0LB_1RG0RF_1LG1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_15 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1LC0RF_1RA1RG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1RC0LF_1LA1LG_0LB0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_16 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1LD_0RE0LC_1RB1LB_1RB0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD1RD_0LE0RC_1LB1RB_1LB0LG_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_17 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_1RC0LG_0RE1RF_1LC1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RE0RD_1LC0RG_0LE1LF_1RC1LE_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_18 : ~halts (TM_from_str "1RB---_1LC1RG_1RB0LD_0LE0LF_1RA1LG_0RG0RA_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LB0RD_0RE0RF_1LA1RG_0LG0LA_0LC0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_19 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LC_1LE1RD_0LF1LF_1RG1LB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RC_1RE1LD_0RF1RF_1LG1RB_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_20 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RD_0RD1RE_1LB0LE_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LD_0LD1LE_1RB0RE_0RF1RG_0RA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_21 : ~halts (TM_from_str "1RB---_1RC0RA_0LD1RE_1LE1RD_1RB0LF_0LD0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RD1LE_1RE1LD_1LB0RF_0RD0RG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_22 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0LG_1LE1LA_0LF0LC_1RA0LE_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0RG_1RE1RA_0RF0RC_1LA0RE_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5107_23 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LF_1RF0LE_0LC0LE_1RB0RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RF_1LF0RE_0RC0RE_1LB0LG_0LF1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5107_24 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB0LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB0RG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
