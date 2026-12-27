(* CTL7D_5007.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5007) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5007_00 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0RD_1RA1RE_1LF1RB_0LG0LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1LE0LD_1LA1LE_1RF1LB_0RG0RF_1LD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_0RE0LC_0RB1RE_1LG1LF_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RF1RD_0LE0RC_0LB1LE_1RG1RF_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_0RG1RC_0LF0LC_1RA0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0LD_0LG1LC_0RF0RC_1LA0RF_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_03 : ~halts (TM_from_str "1RB---_1LC1RB_1RE1RD_1LG0LE_1LF0RC_0RA0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE1LD_1RG0RE_1RF0LC_0LA0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_04 : ~halts (TM_from_str "1RB---_1LC1RC_1LE0RD_1LA0RB_1LF1LG_0RC1LD_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RE0LD_1RA0LB_1RF1RG_0LC1RD_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1LE0RE_0RB1RF_1RC0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG1RD_1RE0LE_0LB1LF_1LC0LD_0RA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB0LG_1RA0RF_0RD1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB0RG_1LA0LF_0LD1LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5007_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LB1RE_1RA0RG_1RD1RB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB1LE_1LA0LG_1LD1LB_1RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_08 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE1RG_1RA0LE_0RG1LF_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE1LG_1LA0RE_0LG1RF_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_09 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_1RA0LF_0LE1LB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_1LA0RF_0RE1RB_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LE_0LF0LD_1RF0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RE_0RF0RD_1LF0LB_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LE_0LF0LG_1RF0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RE_0RF0RG_1LF0LB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE1LB_0LF0LG_1RF0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE1RB_0RF0RG_1LF0LB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1RE0LC_0LF0RD_0RB1RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1LE0RC_0RF0LD_0LB1LA_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_14 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LE_0RE0RG_1LE0LF_0LB1RA_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD0RE_0LE0LG_1RE0RF_0RB1LA_1LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_15 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1LG0RE_1LD1RF_1RD0RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1RG0LE_1RD1LF_1LD0LA_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_16 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RA0LE_1LF0RE_0LD0LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LA0RE_1RF0LE_0RD0RC_0RG1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_17 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RB_1RA0LE_1LF0RE_0LD0LC_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LB_1LA0RE_1RF0LE_0RD0RC_1LB0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_18 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0LC_1LE0LC_1RF0LD_0RG0RE_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0RC_1RE0RC_1LF0RD_0LG0LE_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_19 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LD0LE_0LG0LF_1LE0LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RD0RE_0RG0RF_1RE0RE_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5007_20 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LD_0RE0LG_1LE0LF_1LC0LA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD0RD_0LE0RG_1RE0RF_1RC0RA_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_21 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LE_1RF0LC_0LD0RA_0LD1RG_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RE_1LF0RC_0RD0LA_0RD1LG_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_22 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LE_1RF0LC_1RE1LC_1RG0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RE_1LF0RC_1LE1RC_1LG0LD_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_23 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_0RE0LE_1LC1RF_0LG1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_0LE0RE_1RC1LF_0RG1LA_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5007_24 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1LE_1RE0LA_1LF0LF_1RG0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD1RE_1LE0RA_1RF0RF_1LG0RE_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
