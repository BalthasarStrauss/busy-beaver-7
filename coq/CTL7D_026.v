(* CTL7D_026.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 26) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0LB0LE_1LG1RF_0RC0RA_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LF_0RB0RE_1RG1LF_0LC0LA_1LG0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_01 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RE_0RE1RC_1LF1LA_0LB0LF_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD1LE_0LE1LC_1RF1RA_0RB0RF_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_02 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1RE0LE_1LD0LF_1LC0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LG_1LE0RE_1RD0RF_1RC0LA_1RD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_03 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC0RA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC0LA_0RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_04 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RF_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LF_0RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_05 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RF_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LF_0RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_06 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RF_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LF_0RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LF_1RC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LE_1LD0LF_1LC1RG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RE_1RD0RF_1RC1LG_0RB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LF_1LD0LC_1LD0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RF_1RD0RC_1RD0RG_1RC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_026_10 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_1RE0LF_1LE1LC_1LD0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_1LE0RF_1RE1RC_1RD0RG_1RC0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LE_0LF0LC_0LF1LC_1RG0RB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RE_0RF0RC_0RF1RC_1LG0LB_0LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_0LB0LB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_0RB0RB_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LG_0LF0LE_1RA0LC_1RD0LB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RG_0RF0RE_1LA0RC_1LD0RB_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_0LB0LB_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_0RB0RB_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_15 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1LG_0LF0LE_1RA0LC_0LB0RD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1RG_0RF0RE_1LA0RC_0RB0LD_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_16 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0RC0LE_0LC0LF_0LG0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0LC0RE_0RC0RF_0RG0LG_1LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_17 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RA_1LG0LC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LA_1RG0RC_1LB0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_18 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LF_0RE1LF_1LC1RG_1LG0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RF_0LE1RF_1RC1LG_1RG0RC_1LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_19 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0LG_0RE1LF_1LE1RF_1RB0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0RG_0LE1RF_1RE1LF_1LB0RC_1RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_20 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RF1LE_1RC0LD_1RG1RA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LF_1LF1RE_1LC0RD_1LG1LA_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_026_21 : ~halts (TM_from_str "1RB---_1RC0RC_0LD1RD_0RB1RE_1LF1RA_1LG0LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD1LD_0LB1LE_1RF1LA_1RG0RF_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_22 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_0LB0LE_1RA0LF_1RD0LD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_0RB0RE_1LA0RF_1LD0RD_0RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_23 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RG_1LE1LF_1RB0LD_0LE0LG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD1LG_1RE1RF_1LB0RD_0RE0RG_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_026_24 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RB_1LF1LE_0LA0LD_0LB1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LB_1RF1RE_0RA0RD_0RB1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
