(* CTL7D_360.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 360) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RC0LE_1LD0RG_1LD1LA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LC0RE_1RD0LG_1RD1RA_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_01 : ~halts (TM_from_str "1RB---_1LC1LB_0LE1LD_1LC0LD_0RF1RF_1RG0LE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RE1RD_1RC0RD_0LF1LF_1LG0RE_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_02 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LC_0LE1RE_0RA0RF_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RC_0RE1LE_0LA0LF_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_360_03 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LC_0LE1RF_1LA0LD_0RF1RG_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LD0RC_0RE1LF_1RA0RD_0LF1LG_1RE1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_04 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LC0LC_0RA1RF_1RG0LC_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RC0RC_0LA1LF_1LG0RC_0LC1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_360_05 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1RB1LG_0RF1RE_0LA0RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1LB1RG_0LF1LE_0RA0LF_1RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_06 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0LB_1LB1RE_1LE0RF_1RD1RG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RA0RB_1RB1LE_1RE0LF_1LD1LG_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_07 : ~halts (TM_from_str "1RB---_1LC1LD_1LE1RB_0LB1LB_0RF1RG_1RA1RE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RE1LB_0RB1RB_0LF1LG_1LA1LE_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1RB_0LB1LB_0RG1RF_1RB0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE1LB_0RB1RB_0LG1LF_1LB0LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_09 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1LA0RF_1LB0LE_0RG1RC_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1RA0LF_1RB0RE_0LG1LC_0RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_10 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_0LC1LB_0RA1RF_0RG0RB_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LE0RD_0RC1RB_0LA1LF_0LG0LB_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0LF_1LA0RF_0RE1LC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0RF_1RA0LF_0LE1RC_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_12 : ~halts (TM_from_str "1RB---_1LC1RA_1RD0LC_1RE0LB_1RF0RD_1LG0RG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LD0RC_1LE0RB_1LF0LD_1RG0LG_1LC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_13 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_1LE1LC_1RF0LD_1RG0RE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_1RE1RC_1LF0RD_1LG0LE_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_360_14 : ~halts (TM_from_str "1RB---_1LC1RC_1LE1LD_1LB0LC_1RF0LE_1RG0RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RE1RD_1RB0RC_1LF0RE_1LG0LD_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_15 : ~halts (TM_from_str "1RB---_1LC1RD_1LD0LC_1RE0LD_1RB1RF_0LG0RF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RD0RC_1LE0RD_1LB1LF_0RG0LF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_16 : ~halts (TM_from_str "1RB---_1LC1RD_1LE1RB_1RC0RA_1RG0LF_1LE0LE_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE1LB_1LC0LA_1LG0RF_1RE0RE_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_17 : ~halts (TM_from_str "1RB---_1LC1RE_1LG1LD_0RE1LC_0RA0RF_1RA0LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RG1RD_0LE1RC_0LA0LF_1LA0RF_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_18 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB1RG_1LD1LF_0LG0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB1LG_1RD1RF_0RG0RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_19 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB1RG_1RA1LF_0LG0LF_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB1LG_1LA1RF_0RG0RF_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_20 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LD_0RB0LF_1RB0RC_0RE1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD1RD_0LB0RF_1LB0LC_0LE1RG_0RE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_21 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RF0LC_1RB0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LF0RC_1LB0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_22 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0LD_1RE0RB_1RA0LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0RD_1LE0LB_1LA0RG_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_23 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1LB0RD_0RG0LG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1RB0LD_0LG0RG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_360_24 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LC_0LE0RE_0RF0LC_1RB0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RC_0RE0LE_0LF0RC_1LB0LG_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
