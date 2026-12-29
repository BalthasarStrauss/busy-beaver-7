(* CTL7D_6558.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6558) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LG0RA_0RB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RG0LA_0LB0LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LG_1LB0RA_0RB0RD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RG_1RB0LA_0LB0LD_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_03 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LB_1LD0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RB_1RD0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6558_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LB1LF_1RC1LG_0LD0LB_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RB1RF_1LC1RG_0RD0RB_0RA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_05 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0LG_1LE1RC_0LF1RF_1LC0RA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0RG_1RE1LC_0RF1LF_1RC0LA_0RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_06 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LF_0RE1RA_1LF1LB_0LG0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RF_0LE1LA_1RF1RB_0RG0RE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_07 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RD_0RG0LF_1LE0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LD_0LG0RF_1RE0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RF_1LD0LE_1RA1RC_0RG0LA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0LF_1RD0RE_1LA1LC_0LG0RA_0RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_09 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1RG_1LE1LC_0RF0LC_1LC0RA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1LG_1RE1RC_0LF0RC_1RC0LA_0LC1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6558_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RC_0LE0LF_0LA1RC_1RG0LD_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LC_0RE0RF_0RA1LC_1LG0RD_0RB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6558_11 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RA_1LE0RG_0LB0RF_1LD0LF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LA_1RE0LG_0RB0LF_1RD0RF_1LE0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RE1RD_1LB1LB_0LF0RG_0RD0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE1LD_1RB1RB_0RF0LG_0LD0RD_0LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_13 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1LC_1RE0LG_1RA1LF_0LC1RD_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD1RC_1LE0RG_1LA1RF_0RC1LD_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_14 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1RD_0RG0LE_0LF1RC_1LD0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LE1LD_0LG0RE_0RF1LC_1RD0RD_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6558_15 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_0RF0RF_1RC0RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_0LF0LF_1LC0LA_0RC1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6558_16 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RF0RD_0RG0RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LF0LD_0LG0LA_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_17 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RG_1LG0RE_0LC0RF_1LE0RA_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD1LG_1RG0LE_0RC0LF_1RE0LA_0LC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_18 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RA_1LB1RF_1RA1LF_0RG0LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LA_1RB1LF_1LA1RF_0LG0RD_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6558_19 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_1LE0LD_0LF0LF_1RA1LG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_1RE0RD_0RF0RF_1LA1RG_1RC0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_20 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1LG_1RE0LE_1LD0LF_1LD0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB1RG_1LE0RE_1RD0RF_1RD0LG_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_21 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_1LF1RE_0LG0RD_0LG1LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_1RF1LE_0RG0LD_0RG1RE_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_22 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1RE0LD_0RF0RC_0LC1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1LE0RD_0LF0LC_0RC1LA_1RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_23 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LG_0LE1LE_1LB0LC_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0RG_0RE1RE_1RB0RC_0LG0RD_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6558_24 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LE_1RE0LF_1LD0RB_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0RE_1LE0RF_1RD0LB_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
