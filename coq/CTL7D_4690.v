(* CTL7D_4690.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4690) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_00 : ~halts (TM_from_str "1RB---_0LC0LB_1RD1LA_1LE1RG_0LE0LF_1LC1LB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_1LD1RA_1RE1LG_0RE0RF_1RC1RB_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_0RC1RD_1LF0LC_1RD1LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_0LC1LD_1RF0RC_1LD1RB_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_02 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1LA_1LC0LD_0RE0RF_1LG0LC_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1LE1RA_1RC0RD_0LE0LF_1RG0RC_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LD_1RE1LC_0RF1RG_1RC1RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RD_1LE1RC_0LF1LG_1LC1LB_1LA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_04 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LA_1RE0RD_1LF0RE_1LG0RB_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1LD1RA_1LE0LD_1RF0LE_1RG0LB_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4690_05 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC0RF_1LG1LF_1LD0LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC0LF_1RG1RF_1RD0RB_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4690_06 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RF_1LB0LG_1LA0RC_1RC1RF_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LF_1RB0RG_1RA0LC_1LC1LF_0RB0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_07 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LF_1LC1RE_1RD0LG_0LG1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RF_1RC1LE_1LD0RG_0RG1RE_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_1RE0LD_0RB1RF_1LF1RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_1LE0RD_0LB1LF_1RF1LC_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_1RE0LD_0RB1RF_1RG1RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_1LE0RD_0LB1LF_1LG1LC_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_10 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RF_1LE1RG_0LD1LB_1LF1LA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LF_1RE1LG_0RD1RB_1RF1RA_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_11 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_1LE0LB_1RF0RD_1RG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RB1LC_1RE0RB_1LF0LD_1LG1LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_12 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0LD_1RD1RA_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE0RD_1LD1LA_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_13 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1RD_1LA0LD_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LE1LD_1RA0RD_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_14 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RG0LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LG0RC_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_15 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0RD_0LG1LE_1RB0RE_0LC0LD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RF0LD_0RG1RE_1LB0LE_0RC0RD_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_16 : ~halts (TM_from_str "1RB---_1LC1LB_0RF0LD_0LE1LC_1LA0RE_1LE1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LF0RD_0RE1RC_1RA0LE_1RE1LG_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4690_17 : ~halts (TM_from_str "1RB---_1LC1LD_1LD1LB_1LE0LB_1RF0RF_1RG1RF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RD1RB_1RE0RB_1LF0LF_1LG1LF_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_18 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LA_1RE0LB_1LF0RG_1LC0LE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RA_1LE0RB_1RF0LG_1RC0RE_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_19 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_0RG0LE_0RD1LB_1LC0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_0LG0RE_0LD1RB_1RC0RF_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_20 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RA_1LB1LE_0RE0RF_1RF0LD_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD1LA_1RB1RE_0LE0LF_1LF0RD_1RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4690_21 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RB_1LC1LE_1LF1RF_0RB0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LB_1RC1RE_1RF1LF_0LB0RF_1LA0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_22 : ~halts (TM_from_str "1RB0LA_1LC---_1LA0LD_1LE1RF_1RF1LG_1RD0RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RA0RD_1RE1LF_1LF1RG_1LD0LE_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_23 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RD0LC_1RA1LE_0RF1LB_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LD0RC_1LA1RE_0LF1RB_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4690_24 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_1LB0RA_0RD0LD_1LG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RF_1RB0LA_0LD0RD_1RG0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
