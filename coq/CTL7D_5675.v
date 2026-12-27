(* CTL7D_5675.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5675) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_0RA1RA_0RG1LB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_0LA1LA_0LG1RB_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1LD_0LB1LD_1LC0RA_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LE1RD_0RB1RD_1RC0LA_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0LE1RA_0RF1LB_0LB0RA_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RE1LD_0RE1LA_0LF1RB_0RB0LA_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_03 : ~halts (TM_from_str "1RB---_0LC1LE_1RC1LD_1LA0LE_0RG1LF_1LE0LC_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LC1RD_1RA0RE_0LG1RF_1RE0RC_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_04 : ~halts (TM_from_str "1RB---_0LC1RB_1RF0LD_0LE0RC_1LC1RB_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LB_1LF0RD_0RE0LC_1RC1LB_0LG1LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_05 : ~halts (TM_from_str "1RB---_0LC1RF_1LG1LD_0LE0RB_1LF0LB_0RG0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RG1RD_0RE0LB_1RF0RB_0LG0RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_06 : ~halts (TM_from_str "1RB---_0RC0LC_0RD---_0RE1LG_1LF0RG_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0LD---_0LE1RG_1RF0LG_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_07 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_0LE0LA_0RF0LF_1LG0RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0RA_0RE0RA_0LF0RF_1RG0LB_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_0RF0RG_1LG1RB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_0LF0LG_1RG1LB_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RG_0LD1RA_1LE0RF_---1LB_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LG_0RD1LA_1RE0LF_---1RB_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LC1LA_1LG0RF_0RE0RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RC1RA_1RG0LF_0LE0LB_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_11 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RC_1LE0LC_0LF1LF_0RG0LE_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD1LC_1RE0RC_0RF1RF_0LG0RE_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_12 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RE_1LC1LA_0RD0RD_1LG0RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LE_1RC1RA_0LD0LD_1RG0LB_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5675_13 : ~halts (TM_from_str "1RB---_0RC1LC_1LA1RD_1RA0LE_0LD1LF_0RF1LG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RA1LD_1LA0RE_0RD1RF_0LF1RG_0LG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_14 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RC_1LE0LD_1LB0LF_0RB0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LC_1RE0RD_1RB0RF_0LB0LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_15 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LC_1LE0LG_0LF1LC_0RG0LA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RC_1RE0RG_0RF1RC_0LG0RA_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5675_16 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0RA_0LE1RB_1LF1LD_1RE0LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0LA_0RE1LB_1RF1RD_1LE0RG_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_17 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LC_1LE1LG_0RF1LC_0LG0RE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RC_1RE1RG_0LF1RC_0RG0LE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_18 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LE_1RF0RC_1LC0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0LE0RD_0RB0RE_1LF0LC_1RC0LG_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5675_19 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_0RD0RE_1LF0RA_0LF1LG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_0LD0LE_1RF0LA_0RF1RG_1RC0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5675_20 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LC_1LE0RA_0LE0LF_1LC1RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RC_1RE0LA_0RE0RF_1RC1LG_0LG0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_21 : ~halts (TM_from_str "1RB---_1LC0LD_1RD1LB_1RF0LE_1LG0RC_1RB0RG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LD1RB_1LF0RE_1RG0LC_1LB0LG_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_22 : ~halts (TM_from_str "1RB---_1LC0LG_0RA1LD_1RC1RE_1LF0RD_0RE0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LA1RD_1LC1LE_1RF0LD_0LE0RG_0RF0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_23 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LB0LD_0RF1LE_0RD1RF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RB0RD_0LF1RE_0LD1LF_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5675_24 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1RC_1RE0LD_0RF1RA_0LC1RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD1LC_1LE0RD_0LF1LA_0RC1LG_0LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
