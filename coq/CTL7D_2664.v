(* CTL7D_2664.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2664) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_00 : ~halts (TM_from_str "1RB---_0LC0LC_0RE1LD_1LE1RE_1RF1RG_1RA0RD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_0LE1RD_1RE1LE_1LF1LG_1LA0LD_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LF1RD_1RE0RF_1RC0RA_1RD0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RF1LD_1LE0LF_1LC0LA_1LD0RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_02 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE0LG_1RF1LC_1RD1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE0RG_1LF1RC_1LD1LE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1LD_0LE1RB_1RF0LD_1RF0RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LA1RD_0RE1LB_1LF0RD_1LF0LB_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_04 : ~halts (TM_from_str "1RB---_0LC1LG_1RD1LB_1LE0RG_1LC0LF_0RE1LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1LD1RB_1RE0LG_1RC0RF_0LE1RE_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_05 : ~halts (TM_from_str "1RB---_0LC1RD_0RG1LA_1LE0LF_0RC1LD_1LD0RE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0LG1RA_1RE0RF_0LC1RD_1RD0LE_1RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2664_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LA0LC_1LE1RG_0LE0LF_1RE1LC_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RA0RC_1RE1LG_0RE0RF_1LE1RC_0LG0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_07 : ~halts (TM_from_str "1RB---_0RC0LB_0LD0LE_1RE1RG_0RF0LC_1LC0RA_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0RD0RE_1LE1LG_0LF0RC_1RC0LA_1LG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2664_08 : ~halts (TM_from_str "1RB---_0RC0LD_1LA0RE_0LE1LD_1RF0LF_0RC0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA0LE_0RE1RD_1LF0RF_0LC0RG_1LG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1LA_1LE1RG_1LF1RF_0LB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1RA_1RE1LG_1RF1LF_0RB0LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_10 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_0LF1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_0RF1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_11 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RF_1LE1RD_1RA0LF_0LE0LB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LF_1RE1LD_1LA0RF_0RE0RB_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_12 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LF_1LE0RA_0RC0LD_1LG1RC_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RF_1RE0LA_0LC0RD_1RG1LC_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LC_0LE1RG_0LF0LC_1RF0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RC_0RE1LG_0RF0RC_1LF0LB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_14 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RD_0LE0RA_0LG0RF_1RE0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LD_0RE0LA_0RG0LF_1LE0RE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_15 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RA_1RE0RC_1LB0LE_1RE0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LA_1LE0LC_1RB0RE_1LE0RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_16 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_0RE0LB_1LE1RF_1RG0LC_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_0LE0RB_1RE1LF_1LG0RC_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_17 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LG_0LB1RA_0RF0RG_1LG1LA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RG_0RB1LA_0LF0LG_1RG1RA_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_18 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1LC_0LE0RG_1LB0LF_1LE0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD1RC_0RE0LG_1RB0RF_1RE0RD_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_19 : ~halts (TM_from_str "1RB---_0RC1RG_1LC1RD_1LE0LE_1RF0LD_0RA0RD_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RC1LD_1RE0RE_1LF0RD_0LA0LD_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_20 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LF_1LE0RE_0RG1LA_1LC0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD1RF_1RE0LE_0LG1RA_1RC0RD_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2664_21 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_0LE0LB_0RB1RA_1RG0RC_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_0RE0RB_0LB1LA_1LG0LC_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_22 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LC_1LB0RE_1LC1RF_1RG1LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD0RC_1RB0LE_1RC1LF_1LG1RD_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_23 : ~halts (TM_from_str "1RB---_1LC0LB_1RG0LD_0RE1LE_1LF1RF_1RG1RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LG0RD_0LE1RE_1RF1LF_1LG1LB_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2664_24 : ~halts (TM_from_str "1RB---_1LC0LE_0LA0LD_1RA1RE_1LB0RF_0RG0LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RA0RD_1LA1LE_1RB0LF_0LG0RB_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
