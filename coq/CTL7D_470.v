(* CTL7D_470.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 470) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_0RA1LE_1RD0RF_---1RD_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_0LA1RE_1LD0LF_---1LD_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1RC_1RE1LA_1RF1RB_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RD1LC_1LE1RA_1LF1LB_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_---1LD_1LA0LA_0RC1RF_1RG0RA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_---1RD_1RA0RA_0LC1LF_1LG0LA_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RD1LD_0LE---_1RF0LC_1LA0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0LD1RD_0RE---_1LF0RC_1RA0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_0RG1LD_1LA1LF_1RG1RA_0LB---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0LG1RD_1RA1RF_1LG1LA_0RB---_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_1LA1LF_1RG1RA_0LB---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_1RA1RF_1LG1LA_0RB---_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LB1LD_1LA0LA_0RB0RF_0RC0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RB1RD_1RA0RA_0LB0LF_0LC0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_07 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LE1LD_0RE1LC_1RA0LF_1LC0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RE1RD_0LE1RC_1LA0RF_1RC0LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_08 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF1LD_1LA1LC_---0RC_1LD0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LF1RD_1RA1RC_---0LC_1RD0LA_1RC0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_1RF1RD_1LE0RE_1RC1LA_1RA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1LF1LD_1RE0LE_1LC1RA_1LA---_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_470_10 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1LD_0LE1RF_0LC1LB_1RC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1RD_0RE1LF_0RC1RB_1LC0LA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_11 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LD1LD_1RE1LF_---0RF_1RA1LC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LG_0RD1RD_1LE1RF_---0LF_1LA1RC_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_12 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_0RE1RD_1LB1RF_1LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LD1RC_0LE1LD_1RB1LF_1RG1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_13 : ~halts (TM_from_str "1RB0LG_0LC1LB_0RD1LA_1RE0RG_1LB0RF_---1RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_0LD1RA_1LE0LG_1RB0LF_---1LD_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_14 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LD1LB_0RE0LG_---1RF_1RG1RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1RD1RB_0LE0RG_---1LF_1LG1LD_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_470_15 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LA1LD_1RF0RB_1LD0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LE1RD_1RA1RD_1LF0LB_1RD0LE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_16 : ~halts (TM_from_str "1RB0LG_0LC1LC_0RD1LC_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_0LD1RC_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_17 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LB_0RE0LF_1LA0RB_---1RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RB_0LE0RF_1RA0LB_---1LE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_18 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0RF0LE_---1RF_1LA1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_0LF0RE_---1LF_1RA1LD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_19 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_1RD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_1LD0RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_20 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RF1LD_0LE1LB_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LF1RD_0RE1RB_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_21 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RF1LD_0LE1LC_0RB0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LF1RD_0RE1RC_0LB0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_22 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RF1RD_1LE0RE_1RC1LA_1RA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LF1LD_1RE0LE_1LC1RA_1LA---_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_23 : ~halts (TM_from_str "1RB0LG_0LC1LD_---1LA_1LF0RE_1RD1LE_1LA1LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_---1RA_1RF0LE_1LD1RE_1RA1RF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_470_24 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RF1LD_0LE1LD_0RB0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1LF1RD_0RE1RD_0LB0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
