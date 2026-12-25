(* CTL7D_426.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 426) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_426_00 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RF_1RE0LE_1LF0RA_1RG0LF_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0LF_1LE0RE_1RF0LA_1LG0RF_0LD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_01 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0LC_0RF0RE_1RD0LF_1LG1RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0RC_0LF0LE_1LD0RF_1RG1LB_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_02 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_1LE0LD_0LF0LG_1RF0RB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LG_1RE0RD_0RF0RG_1LF0LB_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_03 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_0RE0LE_1RF0LC_1LG0LB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RG_0LE0RE_1LF0RC_1RG0RB_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_1RG0LC_1LF1LE_0RG1LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_1LG0RC_1RF1RE_0LG1RA_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_05 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LG_1RF1LE_0LB1LC_1RA0RF_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RG_1LF1RE_0RB1RC_1LA0LF_0RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LB0LE_0RC0LD_1RC0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1RB0RE_0LC0RD_1LC0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_07 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LB0LE_0RG0LD_1RC0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1RB0RE_0LG0RD_1LC0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RG1RA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LG1LA_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RE0LE_1RB0LD_0RG1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LE0RE_1LB0RD_0LG1LA_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_10 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LF_1RE0RC_1LF0RG_1LC0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RF_1LE0LC_1RF0LG_1RC0RC_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_11 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LG_0RE0RF_1LC0LD_0LE0RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RG_0LE0LF_1RC0RD_0RE0LA_1RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_12 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RE_0LE0RF_1LG0LF_1RA1LD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0LE_0RE0LF_1RG0RF_1LA1RD_0RC1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_13 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LD_1RE0LC_1LB0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RD_1LE0RC_1RB0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_14 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1LE_1LE0RG_0LF0LE_0RG1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD1RE_1RE0LG_0RF0RE_0LG1RG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_15 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RG_1LE0RB_1LF1LD_1LA1RG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD1LG_1RE0LB_1RF1RD_1RA1LG_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_16 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1LB_1RE0LG_1RF0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD1RB_1LE0RG_1LF0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_17 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_1LF0RB_1RD0LC_0LF1LB_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LG_1RF0LB_1LD0RC_0RF1RB_0RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_18 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_0LE0LC_0RF0LD_1RG1RA_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_0RE0RC_0LF0RD_1LG1LA_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_19 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RG0LD_1RE0RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LG0RD_1LE0LD_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_20 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LB0LG_1RA1LF_1LG1LC_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LB_1RB0RG_1LA1RF_1RG1RC_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_21 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RD_1RB1LE_1LF0RD_1LG0LE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LD_1LB1RE_1RF0LD_1RG0RE_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_22 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LD_1RE0LF_1LF0RG_1LD0LE_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RD_1LE0RF_1RF0LG_1RD0RE_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_426_24 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LB_1RE1LD_1LF1RG_1LC0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RB_1LE1RD_1RF1LG_1RC0RF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
