(* CTL7D_5368.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5368) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_00 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1LB_0RE1RC_1LB1RF_1RG1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0LD1RB_0LE1LC_1RB1LF_1LG1LA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RA0LD_1RE1LE_1LF0RG_1LC0LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LA0RD_1LE1RE_1RF0LG_1RC0RC_0LB1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_02 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RD_1RE0LB_1RF0RA_1RG0LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD1LD_1LE0RB_1LF0LA_1LG0RF_1RD0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RB_0LD0LE_1LF0LA_0RF1RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LB_0RD0RE_1RF0RA_0LF1LG_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0LE0RG_0RF1LC_1RB1RD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0RE0LG_0LF1RC_1LB1LD_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RA_1LE0LE_1LF1LC_0RG0LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LA_1RE0RE_1RF1RC_0LG0RC_1RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0LA_0RG0LE_1RF1LE_1LC1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA0RA_0LG0RE_1LF1RE_1RC1LG_0LB0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_07 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0RD_0RE1RB_1RF0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0LD_0LE1LB_1LF0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5368_08 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RG_0RE1LG_1RF0RA_0RG1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_0RD1LG_0LE1RG_1LF0LA_0LG1LD_0RB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_1LB0RE_1RF1RC_1RG0RC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD0RB_1RB0LE_1LF1LC_1LG0LC_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_11 : ~halts (TM_from_str "1RB---_1LC0RC_0LD0LB_0RE0LE_1LD1LF_0RG0RA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD0RB_0LE0RE_1RD1RF_0LG0LA_0RF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF0LG_1RD1LC_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF0RG_1LD1RC_0RC0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_0RA0LG_0RF1LF_1RD1LC_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_0LA0RG_0LF1RF_1LD1RC_0RC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_1RD1LB_1RB0RF_1RG0LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_1LD1RB_1LB0LF_1LG0RG_1RA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5368_15 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_1LE1RA_0LF0LD_0RA0LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LD0RC_1RE1LA_0RF0RD_0LA0RG_0LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5368_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE1LG_1LA0LG_1RB1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE1RG_1RA0RG_1LB1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5368_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1RD_0LE1LD_1LA0LG_1LF1RB_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1LD_0RE1RD_1RA0RG_1RF1LB_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_18 : ~halts (TM_from_str "1RB---_1LC0RG_0RA1RD_0RC1RE_1LF0LF_1RC0LE_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LA1LD_0LC1LE_1RF0RF_1LC0RE_1LE1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_19 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_0LB0RE_1RF1RA_0RG0RE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1LE0RD_0RB0LE_1LF1LA_0LG0LE_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_20 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB1LC_0RA1RF_1RG0RC_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB1RC_0LA1LF_1LG0LC_0RB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_21 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_0LE0RA_1RE0LD_1RA0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_0RE0LA_1LE0RD_1LA0LG_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5368_22 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LF_1LE0RF_1LG0LB_1RC1RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD0RF_1RE0LF_1RG0RB_1LC1LB_1RA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_23 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_0LG0LC_1RF0RD_0RB0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LE_0RG0RC_1LF0LD_0LB0LG_0LB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5368_24 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RG_1LB0LE_0LD1LF_1LE0RA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LG_1RB0RE_0RD1RF_1RE0LA_0LG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
