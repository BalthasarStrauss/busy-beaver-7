(* CTL7D_5229.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5229) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5229_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RF0LD_1RE1LA_1LB1RF_0RG0LD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LF0RD_1LE1RA_1RB1LF_0LG0RD_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_01 : ~halts (TM_from_str "1RB---_0LC0LE_0RG1RD_1LE---_1RC1LF_0LE0LB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LG1LD_1RE---_1LC1RF_0RE0RB_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LB1RE_1LG0LF_0LA1RE_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_0RB1LE_1RG0RF_0RA1LE_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_03 : ~halts (TM_from_str "1RB---_0LC1LE_1RA0RD_1LB1RE_1RF0LB_0RB1RG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LA0LD_1RB1LE_1LF0RB_0LB1LG_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_04 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0LG_1RE1LB_1RF0LB_1RG0RA_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0RG_1LE1RB_1LF0RB_1LG0LA_1RE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5229_05 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LB_1RE1LB_1RC1RF_0RD1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RB_1LE1RB_1LC1LF_0LD1LG_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RA_1RE1LD_1LF0LG_1RB0LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LA_1LE1RD_1RF0RG_1LB0RE_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RA_1RB0LF_1RF1RB_1LD0LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LA_1LB0RF_1LF1LB_1RD0RG_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5229_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RD_1LE0LF_1RF0LC_1RA0RA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LD_1RE0RF_1LF0RC_1LA0LA_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RD_1LE0RB_1LG1LF_1RG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LD_1RE0LB_1RG1RF_1LG1RF_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_10 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0LC_1RE1RG_0LF1RB_0LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0LD0RC_1LE1LG_0RF1LB_0RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5229_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LA_1LE0RB_0LG1LF_0LD1LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RA_1RE0LB_0RG1RF_0RD1RD_0RA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_12 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RG_1LE0RG_1LF0LC_0LG0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LG_1RE0LG_1RF0RC_0RG0LG_0LA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_13 : ~halts (TM_from_str "1RB---_1LB1RC_0LD1RD_1LE0RA_0LG0LF_0LG1LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RD1LD_1RE0LA_0RG0RF_0RG1RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5229_14 : ~halts (TM_from_str "1RB---_1LC0LF_0RA0LD_0LE1LD_0LF0LC_1RG1RF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LA0RD_0RE1RD_0RF0RC_1LG1LF_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_15 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RC_1RF0RA_1LG0LE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE0LC_1LF0LA_1RG0RE_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5229_16 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0LE1LB_1LA1LG_1RB1LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_0RE1RB_1RA1RG_1LB1RF_0RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_17 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RD_0RA1RE_0LF0RF_1LG0RB_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0LD_0LA1LE_0RF0LF_1RG0LB_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LC_1RG1LF_1LE0LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RC_1LG1RF_1RE0RC_1LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5229_19 : ~halts (TM_from_str "1RB---_1LC1RB_1RF0LD_1LE0RG_0LC0LF_1RB0LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LF0RD_1RE0LG_0RC0RF_1LB0RA_1LD1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_20 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LD_1RE0LC_0RA1RF_0RB0RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RD_1LE0RC_0LA1LF_0LB0LG_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_21 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1LC0RF_1RA1RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1RC0LF_1LA1LG_1RF0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5229_22 : ~halts (TM_from_str "1RB---_1RC---_0RD0RG_1LE1LB_0LE1LF_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_0LD0LG_1RE1RB_0RE1RF_0RA0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5229_23 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LE1LB_1RF1RB_1RG1RB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RE1RB_1LF1LB_1LG1LB_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5229_24 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LF0LE_1LD1RC_0LA1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RF0RE_1RD1LC_0RA1LG_0LF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
