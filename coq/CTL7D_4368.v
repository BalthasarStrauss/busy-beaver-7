(* CTL7D_4368.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4368) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4368_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0RA_1LC0LE_1LB1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE0LA_1RC0RE_1RB1LG_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1LB_0LE1LC_0RF0LE_0RA0RF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RD1RB_0RE1RC_0LF0RE_0LA0LF_1RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LG1LD_1LE0RD_1LF0LB_1RB0LE_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RG1RD_1RE0LD_1RF0RB_1LB0RE_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_03 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_1LC0LC_0RA1RF_1RG0LF_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_1RC0RC_0LA1LF_1LG0RF_0LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4368_04 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LB_1LE0LD_1LA1RC_1LD0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RB_1RE0RD_1RA1LC_1RD0LG_1LB1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0RD_1RA1LC_0RF1LF_1RG0RC_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0LD_1LA1RC_0LF1RF_1LG0LC_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LB_0RA0LC_0RD0RF_0RA0RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RB_0LA0RC_0LD0LF_0LA0LG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0LD_1LC0LC_1RE0RF_1LD1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE0RD_1RC0RC_1LE0LF_1RD1LG_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LD_1RE0LC_1LB0RD_0RG0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RD_1LE0RC_1RB0LD_0LG0RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_1LC0LB_1RF0LF_1LA1LB_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RE0RD_1RC0RB_1LF0RF_1RA1RB_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_11 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1LE_1RE0RB_0RF0LG_1LB0RC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD1RE_1LE0LB_0LF0RG_1RB0LC_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4368_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_0LC0LE_0RF1LE_1LD1RB_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LG_0RC0RE_0LF1RE_1RD1LB_0LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1LC1RF_1RA0LC_0RG0RE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD0RE_1RC1LF_1LA0RC_0LG0LE_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RG0LA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LG0RA_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_15 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG1RC_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG1LC_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_16 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LE_1LE0LF_1RG0LD_1LD0RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RE_1RE0RF_1LG0RD_1RD0LC_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_17 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_1LC0LE_1RA1LF_1LG1RD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_1RC0RE_1LA1RF_1RG1LD_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_18 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_1LE0LE_1RB0LD_0RG0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_1RE0RE_1LB0RD_0LG0RA_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_19 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RC1LE_1RB0LF_1RA0LE_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LC1RE_1LB0RF_1LA0RE_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_20 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0RC1LE_1RB0LF_1RA0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_0LC1RE_1LB0RF_1LA0RE_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_21 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1RB1LE_1RB0LF_1RD0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1LB1RE_1LB0RF_1LD0RE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_22 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RA_0LE0RE_1RC0LF_0LG1LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LA_0RE0LE_1LC0RF_0RG1RD_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_23 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_1LE1RD_1RG1LF_0LD0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LG_1RE1LD_1LG1RF_0RD0RE_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4368_24 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RF_0LE0RG_1LA0LC_1RE0LG_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LF_0RE0LG_1RA0RC_1LE0RG_0RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
