(* CTL7D_217.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 217) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_00 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_1RE0RA_1LF1RC_0LC0LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_1LE0LA_1RF1LC_0RC0RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_01 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_1RE0RA_1LF1RC_0LC0LG_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_1LE0LA_1RF1LC_0RC0RG_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_1RE0RE_1RF1RA_1LC0LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RG_1LE0LE_1LF1LA_1RC0RF_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_03 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LB_1RE1LD_0LD0RF_1LE0LA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RB_1LE1RD_0RD0LF_1RE0RA_1RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_04 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LG_0RE0LA_1LF0RF_1LA1LF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0RG_0LE0RA_1RF0LF_1RA1RF_1RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_05 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RB_0RE1LB_1LF1RA_1LC0LG_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0LD0LB_0LE1RB_1RF1LA_1RC0RG_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_06 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RA_0RG0LE_0RC0LF_0LE1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LA_0LG0RE_0LC0RF_0RE1RG_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_07 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LD_1LE1RA_1RF0LE_1LC0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RD_1RE1LA_1LF0RE_1RC0LD_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_08 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RB_1LE1RA_1RF0LE_1LC0RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LB_1RE1LA_1LF0RE_1RC0LD_1RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_09 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RF_0RE0LE_1LF0LC_1LB0RD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LF_0LE0RE_1RF0RC_1RB0LD_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_10 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RD_1RG1LE_1RG0LF_0RD0LE_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LD_1LG1RE_1LG0RF_0LD0RE_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_11 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RD_1RG1LE_1RG0LF_0RE0LE_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LD_1LG1RE_1LG0RF_0LE0RE_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_12 : ~halts (TM_from_str "1RB---_1RC1RA_0RD1RB_1LE1RC_0LF0LE_1RB0LG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0LD1LB_1RE1LC_0RF0RE_1LB0RG_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_13 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0LE_1RE0LD_1LF0LB_1RG0LE_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0RE_1LE0RD_1RF0RB_1LG0RE_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_217_14 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0LE0LE_1LF0LF_0LG0LB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LG_0RE0RE_1RF0RF_0RG0RB_0LB0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_217_15 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0RF0LE_1LF0LF_0LG0LB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LG_0LF0RE_1RF0RF_0RG0RB_0LB0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_16 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_0RE0LE_1RF0LC_1LG1RB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RG_0LE0RE_1LF0RC_1RG1LB_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_17 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RE_0LE0RC_1RG1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LE_0RE0LC_1LG1RF_0RB0RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_18 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RE_1LE1LF_1RB0LF_1LG0LD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LE_1RE1RF_1LB0RF_1RG0RD_0RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_19 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RB_1LE0LF_0RC0LD_1LG0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LB_1RE0RF_0LC0RD_1RG0LB_0RD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_20 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RF_1LE1LG_0LF0RG_1RA0LD_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0LD0LF_1RE1RG_0RF0LG_1LA0RD_0RE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_21 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_1RG0LC_1LF1LE_0LC1LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_1LG0RC_1RF1RE_0RC1RA_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_22 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_1RG0LC_1LF1LE_0LG1LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_1LG0RC_1RF1RE_0RG1RA_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_23 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_1RG0LC_1LF1LE_1LD1LA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_1LG0RC_1RF1RE_1RD1RA_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_217_24 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_1RG0LC_1RF0LC_0RA1RD_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_1LG0RC_1LF0RC_0LA1LD_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
