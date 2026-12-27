(* CTL7D_5350.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5350) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_00 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1LB_0RE1RC_1RF1RF_1RG1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0LD1RB_0LE1LC_1LF1LF_1LG1LA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RD1LC_1RA0LB_1RF1LA_1RG1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LD1RC_1LA0RB_1LF1RA_1LG1LG_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5350_02 : ~halts (TM_from_str "1RB---_0LC0RF_1RE0LD_1LC1RD_0RE1RA_1RG0RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LE0RD_1RC1LD_0LE1LA_1LG0LG_1RB1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_03 : ~halts (TM_from_str "1RB---_0LC1LB_1LE1LD_1LC0LE_1RF1LA_1RG0RF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RE1RD_1RC0RE_1LF1RA_1LG0LF_1RD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5350_04 : ~halts (TM_from_str "1RB---_0LC1RD_1LF1LA_0RE0LF_0RB0RA_0LG0LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RF1RA_0LE0RF_0LB0LA_0RG0RE_1LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LG_1RE0RF_1LF1RA_0LA0LB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RG_1LE0LF_1RF1LA_0RA0RB_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5350_06 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LB_1RE0LB_1RF0RA_1RG0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RB_1LE0RB_1LF0LA_1LG0RF_1RD0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LF_1RE1RB_1LC1LG_1LE0LE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RF_1LE1LB_1RC1RG_1RE0RE_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5350_08 : ~halts (TM_from_str "1RB---_1LB0LC_0LD0LC_0RE1LG_1RF0RA_0RG1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD0RC_0LE1RG_1LF0LA_0LG1LD_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_09 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LB_1LF0RE_1RD0RF_1RE0LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RA0RB_1RF0LE_1LD0LF_1LE0RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_10 : ~halts (TM_from_str "1RB---_1LC0LD_1RB0LB_1LB0RE_1LF1RG_0RF1RD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LB0RB_1RB0LE_1RF1LG_0LF1LD_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_11 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LB_1RG1RE_1LB0RF_1LC0LC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD0RB_1LG1LE_1RB0LF_1RC0RC_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_0RF0RD_1RG1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_0LF0LD_1LG1RF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_13 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RG0RE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LG0LE_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5350_14 : ~halts (TM_from_str "1RB---_1LC0RC_1LD0LD_1RE0LG_0RC1RF_1RG0RE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD0RD_1LE0RG_0LC1LF_1LG0LE_1LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_15 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0RG_0RA1RF_1RG0RC_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0LG_0LA1LF_1LG0LC_0RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_16 : ~halts (TM_from_str "1RB---_1LC1RD_1LA1LB_1RC0RE_0LG1RF_0RB1LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RA1RB_1LC0LE_0RG1LF_0LB1RG_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_17 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0LG_1LA0LF_0RB0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_1RC0RG_1RA0RF_0LB0LG_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_18 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LC_0RF0LE_1LE0LC_1LA0RE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD1RC_0LF0RE_1RE0RC_1RA0LE_0LA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_19 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RG_0LE0LA_1LB1LF_1LE1LE_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LG_0RE0RA_1RB1RF_1RE1RE_0LB0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_20 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0RA_0RE0LE_1RF0RG_1LG0LF_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0LA_0LE0RE_1LF0LG_1RG0RF_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LG_0LF0RE_0RC1RE_1LE0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RG_0RF0LE_0LC1LE_1RE0RE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5350_22 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1LG_0LF0LE_1RE1LD_1RA0LF_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1RG_0RF0RE_1LE1RD_1LA0RF_0LF0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_23 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RC_1RE0RB_1LE1RF_1LE1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LC_1LE0LB_1RE1LF_1RE1RG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5350_24 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RG_1LE1RB_1RA1LF_0LB0LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LG_1RE1LB_1LA1RF_0RB0RE_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
