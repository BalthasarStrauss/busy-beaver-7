(* CTL7D_6277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RF_0LE0LD_0RB1LF_1RC0RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD1LF_0RE0RD_0LB1RF_1LC0LG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LG1LA_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1RF---_1RG1RA_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RF_0RE1RF_1LC---_1RG0RA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LF_0LE1LF_1RC---_1LG0LA_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD0RA_1LB0LF_0LF---_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD0LA_1RB0RF_0RF---_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RB_1LE1RC_0RD0LF_0LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LB_1RE1LC_0LD0RF_0RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_05 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD0RD_0RF1RA_0LE0RC_0RG1LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1LD0LD_0LF1LA_0RE0LC_0LG1RB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LG0LD_1LE---_0LF1LF_0LC0RA_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RG0RD_1RE---_0RF1RF_0RC0LA_1LB1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6277_07 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RE_1LG0RA_0LE1RF_1RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD0LE_1RG0LA_0RE1LF_1LG---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_08 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RB_---0LA_0RB0LF_1LG0LD_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LB_---0RA_0LB0RF_1RG0RD_1LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_09 : ~halts (TM_from_str "1RB1LF_0RC0LG_0RD1RD_1LE---_0LE1RA_0RB0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_0LD1LD_1RE---_0RE1LA_0LB0LF_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1LE1RA_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1RE1LA_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1RE_1RG1RB_0RE0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC1LE_1LG1LB_0LE0RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_12 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RD_1LE1RE_1LA0LG_1LD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LD_1RE1LE_1RA0RG_1RD0LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_13 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD---_1RG0LE_0RF1LA_0RG1LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD---_1LG0RE_0LF1RA_0LG1RD_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_14 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD1RF_0LD1RA_0RB1LF_0LA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD1LF_0RD1LA_0LB1RF_0RA---_0LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_15 : ~halts (TM_from_str "1RB1LG_0RC1LF_0LD---_1RE0LE_1LE0LF_0LF1RA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0RD---_1LE0RE_1RE0RF_0RF1LA_0LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_16 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LE1LA_0RB1LD_1LF0RF_1RA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RE1RA_0LB1RD_1RF0LF_1LA0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_17 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RB_---1LE_1RF0RB_0LD0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LB_---1RE_1LF0LB_0RD0RA_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_18 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD1LE_1LA0RA_0LF1RA_1RD1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD1RE_1RA0LA_0RF1LA_1LD1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6277_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1LA1LC_1LF0RG_1LF0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1RA1RC_1RF0LG_1RF0LD_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_20 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD0LG_1LE1RF_0LE1RD_1LA---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LB_0LD0RG_1RE1LF_0RE1LD_1RA---_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_21 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RE0LD_0RF0RG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LE0RD_0LF0LG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_22 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RD0RC_1LE0LF_1LG1LA_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LD0LC_1RE0RF_1RG1RA_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_23 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LE0LD_0RD1RA_0LC1LF_---1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RE0RD_0LD1LA_0RC1RF_---1RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6277_24 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RD0RA_1LE0RD_1LG1LF_---0LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LD0LA_1RE0LD_1RG1RF_---0RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
