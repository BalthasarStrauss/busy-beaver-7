(* CTL7D_1377.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1377) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_00 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LF_0RE1RE_1LC0LC_1RA0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RF_0LE1LE_1RC0RC_1LA0RD_1LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1377_01 : ~halts (TM_from_str "1RB---_1LB1RC_0RA1RD_1RE0LF_0RB0RG_0LD1LF_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LA1LD_1LE0RF_0LB0LG_0RD1RF_0LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1377_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0RB_1LE1RC_0LF0LE_1RF0RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD0LB_1RE1LC_0RF0RE_1LF0LG_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LB_1RE0RF_1LG0RD_1RD0LC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RB_1LE0LF_1RG0LD_1LD0RC_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0RE0RC_0LF1LG_1RA0RC_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_0LE0LC_0RF1RG_1LA0LC_1RF1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RD1LB_1LC1RE_0RA0LF_0RF0RB_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD1RB_1RC1LE_0LA0RF_0LF0LB_0RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE0RG_1LF0LA_0RD1LB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE0LG_1RF0RA_0LD1RB_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_07 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LB_1LE0LC_1RE0RF_0RA0RG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RD1RB_1RE0RC_1LE0LF_0LA0LG_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1377_08 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1RA0RB_0LF0LG_0LA0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1LA0LB_0RF0RG_0RA0LG_0LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1377_09 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_0RE0LC_1LC1RF_1RG0LB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LE0RD_0LE0RC_1RC1LF_1LG0RB_1LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RB0LG_0RA1RF_1LC0RD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LB0RG_0LA1LF_1RC0LD_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE1LD_1RB0LC_0RA1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE1RD_1LB0RC_0LA1LG_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LF1LD_1LE1RD_1RC0LE_0RA0RG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RF1RD_1RE1LD_1LC0RE_0LA0LG_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1377_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LG0LD_0LE1LA_1LF0LF_0RB1RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG0RD_0RE1RA_1RF0RF_0LB1LB_1RD0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1RB1RA_1RG1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1LB1LA_1LG1LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LD_0LE0LC_0LC1RA_0LA1RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD1RD_0RE0RC_0RC1LA_0RA1LG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE0LB_0LF0LG_0RA1RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE0RB_0RF0RG_0LA1LB_0RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0LC1LE_1RA1RF_0RB0RE_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RB_0RC1RE_1LA1LF_0LB0LE_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1377_18 : ~halts (TM_from_str "1RB---_1LC1LF_0LA0RD_1LB1RE_0RD1RD_1LC1LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RA0LD_1RB1LE_0LD1LD_1RC1RG_0RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_19 : ~halts (TM_from_str "1RB---_1LC1LG_0LD1LC_1RE0LB_0RF0RE_1LB0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_0RD1RC_1LE0RB_0LF0LE_1RB0LD_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_20 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1LE1LB_1RF0LD_1RG0RE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1RE1RB_1LF0RD_1LG0LE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_21 : ~halts (TM_from_str "1RB---_1LC1RB_0LD1LC_1RE0LE_0RF1LF_1LG0RC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RD1RC_1LE0RE_0LF1RF_1RG0LC_0RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_22 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1RC_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1LC_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_23 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LD_0RG0RF_0RC1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RD_0LG0LF_0LC1RE_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1377_24 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LG_1RF1RA_1RE0RB_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RG_1LF1LA_1LE0LB_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
