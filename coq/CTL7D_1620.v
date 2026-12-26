(* CTL7D_1620.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1620) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_01 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RF_1LE0LB_1RC0RG_0RA0RE_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LF_1RE0RB_1LC0LG_0LA0LE_0LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_02 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_0RF0LE_1LB0LA_1RG1RD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_0LF0RE_1RB0RA_1LG1LD_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_03 : ~halts (TM_from_str "1RB---_0LC0RD_1RD1LA_1LE0RG_0LB0LF_0RC0LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1LD1RA_1RE0LG_0RB0RF_0LC0RA_0LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB0LG_0RA1RF_1LG0RD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LB0RG_0LA1LF_1RG0LD_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_05 : ~halts (TM_from_str "1RB---_0LC0RE_1RA0RD_1LB0LD_0LF0RG_1RC1RD_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LA0LD_1RB0RD_0RF0LG_1LC1LD_1RG1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_06 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LC_1LE0LB_1RB0LA_1RD1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RC_1RE0RB_1LB0RA_1LD1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_07 : ~halts (TM_from_str "1RB---_0LC0RF_1RA0LD_1LE0RE_1LB0LE_0RG1RD_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LA0RD_1RE0LE_1RB0RE_0LG1LD_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_08 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1LE1RC_0RF1RG_1RA1RE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1RE1LC_0LF1LG_1LA1LE_1LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1620_09 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_1LB0LB_0RF1RG_0RA0RB_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LE1RD_1RB0RB_0LF1LG_0LA0LB_0LC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_10 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE0LB_1RG0RF_0RC1RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1LC_1LE0RB_1LG0LF_0LC1LA_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_11 : ~halts (TM_from_str "1RB---_0LC1RC_1RC1LD_0RE0LF_1LB0LE_1LE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_1LC1RD_0LE0RF_1RB0RE_1RE0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_12 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1LC0LC_1RF0RC_1LD1LB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE0RD_1RC0RC_1LF0LC_1RD1RB_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_13 : ~halts (TM_from_str "1RB---_0RC0LB_0RD1RG_1RE0LF_1RF0RA_1LD1LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0LD1LG_1LE0RF_1LF0LA_1RD1RG_0LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RE_1LB0LF_1RB1RA_0LD0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LE_1RB0RF_1LB1LA_0RD0RG_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1620_15 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RE_1LB0LF_1RC0RA_1LG0RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD1LE_1RB0RF_1LC0LA_1RG0LE_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_16 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RG_1LD0LE_0LA1RA_1LD0RB_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LG_1RD0RE_0RA1LA_1RD0LB_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_17 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_1LE0RA_1LF0LF_0RG0LE_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_1RE0LA_1RF0RF_0LG0RE_1RD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_18 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RB_1LD1LE_0LF1LA_1RB1LF_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LB_1RD1RE_0RF1RA_1LB1RF_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_19 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1RF0LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1LF0RG_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_20 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LC_1RE1LB_0RF0RD_1LG0RC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RC_1LE1RB_0LF0LD_1RG0LC_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1620_21 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LC_1RE0LC_1RC0RF_1RG0RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RC_1LE0RC_1LC0LF_1LG0LA_1LE0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_22 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE1LC_0LA0RD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE1RC_0RA0LD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1620_23 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE0RD_1LF0RC_1RG0LD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_0RE0LD_1RF0LC_1LG0RD_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1620_24 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0LC_1RE1RB_1RG0RF_1RD0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0RC_1LE1LB_1LG0LF_1LD0LA_1RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
