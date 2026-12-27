(* CTL7D_5006.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5006) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_00 : ~halts (TM_from_str "1RB---_1LC0LF_0LD1LD_1LE0LF_1RC0LC_0RA1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD1RD_1RE0RF_1LC0RC_0LA1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LD1LD_1LE1RB_0LF0LC_0RA1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RD1RD_1RE1LB_0RF0RC_0LA1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5006_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0RD_1LA1RC_1LF0RE_1RD1LB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0LD_1RA1LC_1RF0LE_1LD1RB_1RD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_03 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1RC0LC_0RF1LD_1RG1LF_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1LC0RC_0LF1RD_1LG1RF_1RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_04 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0LG_1RF0LC_1RG0RE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0RG_1LF0RC_1LG0LE_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_05 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1LC_1RF0LC_1RG0RE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC1RC_1LF0RC_1LG0LE_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_06 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1LC_1RF0LC_1RG0RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC1RC_1LF0RC_1LG0LE_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_07 : ~halts (TM_from_str "1RB---_1LC0RC_1LE1RD_0RC0RE_1LF1LA_0LG1LE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE1LD_0LC0LE_1RF1RA_0RG1RE_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG0RB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG0LB_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1RG1RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1LG1LE_1LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_1RC1LD_1LF0LC_1LA1LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LB_1LC1RD_1RF0RC_1RA1RG_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_1RC1LD_1LF0LC_1LA1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LB_1LC1RD_1RF0RC_1RA1RG_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1LA1RC_1LB1RF_0RG1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1RA1LC_1RB1LF_0LG1LG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC0LE_1RF1RD_0RG1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC0RE_1LF1LD_0LG1LA_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LC1LB_1RF0LA_0RC1RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_0RC1RB_1LF0RA_0LC1LG_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5006_15 : ~halts (TM_from_str "1RB---_1LC0RF_1LG0LD_1LE1LD_1RB0LC_1RB1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG0RD_1RE1RD_1LB0RC_1LB1LF_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1LC_0RC1RF_1RG1RA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE0RD_0RC1RC_0LC1LF_1LG1LA_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5006_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0RA_1LC0LE_1LE1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE0LA_1RC0RE_1RE1LG_0LF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5006_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1LD_1LE0LB_1LA0RD_0LD1RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF1RD_1RE0RB_1RA0LD_0RD1LG_1LB1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5006_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE0LB_1LA0RD_0LG1RF_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE0RB_1RA0LD_0RG1LF_1RE1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5006_20 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE1LG_0RF1RC_1RA1LD_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_1LE1RG_0LF1LC_1LA1RD_0RF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5006_21 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LB1LA_1LF1LE_1RB0LB_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_1RB1RA_1RF1RE_1LB0RB_0LF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5006_22 : ~halts (TM_from_str "1RB---_1LC1LB_0LF0LD_0RE0LC_1LA0RG_1RF0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RF0RD_0LE0RC_1RA0LG_1LF0LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5006_23 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LB_1RB0RC_1LF0RC_1RG0LA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RB_1LB0LC_1RF0LC_1LG0RA_0LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5006_24 : ~halts (TM_from_str "1RB---_1LC1RA_0LD1RC_1LG0LE_1RF0RE_1RD1LD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_0RD1LC_1RG0RE_1LF0LE_1LD1RD_0LB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
