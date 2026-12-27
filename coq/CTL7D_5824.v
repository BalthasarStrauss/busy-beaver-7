(* CTL7D_5824.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5824) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LD_0RE0LG_1LF1RE_0LA1LD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD1RD_0LE0RG_1RF1LE_0RA1RD_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_01 : ~halts (TM_from_str "1RB---_0LC0RG_0RF1LD_0LE0LD_1RF1LC_0RG0RA_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LF1RD_0RE0RD_1LF1RC_0LG0LA_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_02 : ~halts (TM_from_str "1RB---_0LC1LF_1RA0RD_0RE1LF_1LD1RE_1LG0LB_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LA0LD_0LE1RF_1RD1LE_1RG0RB_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LG1LD_0LE1LA_0RA1RC_1LC0RF_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RG1RD_0RE1RA_0LA1LC_1RC0LF_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_04 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0LB_1LE1RD_1LC1LF_1LC1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_0LD0RB_1RE1LD_1RC1RF_1RC1RG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5824_05 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0RA_0LE1LA_1LF1RF_1RE0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD0LA_0RE1RA_1RF1LF_1LE0RG_1LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB1RC_0LE0LF_1RA0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RB1LC_0RE0RF_1LA0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_07 : ~halts (TM_from_str "1RB---_0RC0LF_0RD1LE_1LB---_0LE1RA_1LF1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD1RE_1RB---_0RE1LA_1RF1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LE_0RE1RD_1LF0LE_1LC0LB_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1RE_0LE1LD_1RF0RE_1RC0RB_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5824_09 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LG_1LE1RF_0RB1LF_0LC0RD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RG_1RE1LF_0LB1RF_0RC0LD_0RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_10 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD0LE_1RC0LF_1LG1RD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD0RE_1LC0RF_1RG1LD_1RB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1LF_1LE1RB_0LE1RD_1LG1LB_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1RF_1RE1LB_0RE1LD_1RG1RB_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_12 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RE_0LE1LD_1LF1LB_1RD1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LE_0RE1RD_1RF1RB_1LD1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RC_1LD1LE_1LF1RE_0LF1LG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LC_1RD1RE_1RF1LE_0RF1RG_1RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_14 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LA_0RB0LE_1LE0LF_0LG0RB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RC1RA_0LB0RE_1RE0RF_0RG0LB_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_15 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RB_0LD1RC_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LB_0RD1LC_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_16 : ~halts (TM_from_str "1RB---_0RC0RF_1LC0RD_1LF0RE_1LE1LA_1LG0RB_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC0LD_1RF0LE_1RE1RA_1RG0LB_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_17 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_1LF0RD_1LG0RB_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_1RF0LD_1RG0LB_0RG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_18 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RD_1LE1LB_0LD1LF_0LF1RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LD_1RE1RB_0RD1RF_0RF1LA_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5824_19 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1LF_0LB1RA_0LF0LG_1LG0LC_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD1RF_0RB1LA_0RF0RG_1RG0RC_0RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_20 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LA_0LE1RE_1LB0RF_1LC0RG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RA_0RE1LE_1RB0LF_1RC0LG_0LE0RD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5824_21 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RA_0LE1RB_1LD1RF_1RE0LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD0LA_0RE1LB_1RD1LF_1LE0RG_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_22 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LA_1LE1RB_0RG0LF_1LE0LE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RA_1RE1LB_0LG0RF_1RE0RE_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5824_23 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RB_1LE0RG_1LF0LE_0RG0RB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0RD1LB_1RE0LG_1RF0RE_0LG0LB_1RD1LA") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5824_24 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LC_1LE0RA_0LE0LF_1LC1RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RC_1RE0LA_0RE0RF_1RC1LG_0LG0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
