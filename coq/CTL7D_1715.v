(* CTL7D_1715.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1715) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_00 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD0RA_0LE1LD_1RB1LF_0LA1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD0LA_0RE1RD_1LB1RF_0RA1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_01 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RB_0LE0LD_0RF0LA_1RF1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LB_0RE0RD_0LF0RA_1LF1RB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_02 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD1RA_1LE0LD_0LF0LE_1RF0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD1LA_1RE0RD_0RF0RE_1LF0LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_03 : ~halts (TM_from_str "1RB1LB_1RC0RA_0LD1RF_0LA1LE_1RG1LD_1RE0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_0RD1LF_0RA1RE_1LG1RD_1LE0RB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_04 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD0LC_0RE1LE_1LA1RF_0RG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD0RC_0LE1RE_1RA1LF_0LG0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_05 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RE_1LE0LD_1LF0RG_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LE_1RE0RD_1RF0LG_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1715_06 : ~halts (TM_from_str "1RB1LB_1RC1LF_0LD1RE_1RB1LA_1LD0RC_1LG0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_0RD1LE_1LB1RA_1RD0LC_1RG0RC_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_07 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1LG1RE_0RF1RB_0RG0RC_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RG_1RG1LE_0LF1LB_0LG0LC_0RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LD_1RG1LE_---0RF_0LC1LF_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RD_1LG1RE_---0LF_0RC1RF_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_1RB1RE_---1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_1LB1LE_---1LG_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0LF1LF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0RF1RF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RF1RE_0RB1LB_---0LG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LF1LE_0LB1RB_---0RG_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_12 : ~halts (TM_from_str "1RB1LC_0LC---_1RC1LD_1RE0LA_1RG0RF_0RG1LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1LC1RD_1LE0RA_1LG0LF_0LG1RE_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_13 : ~halts (TM_from_str "1RB1LC_0LC0RC_1RG1LD_0LE0LF_1RD1LE_---1LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LC_1LG1RD_0RE0RF_1LD1RE_---1RA_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1715_14 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1RC_0LD1RF_0RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1LC_0RD1LF_0LG0RB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_15 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF1LD_0LE0LG_1LA1RE_1LA0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF1RD_0RE0RG_1RA1LE_1RA0LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_16 : ~halts (TM_from_str "1RB1LC_0LC1LA_1RD1LC_0RG1LE_---0LF_0RB0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_1LD1RC_0LG1RE_---0RF_0LB0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1715_17 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE0LF_0LD1RB_1LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RF_1RE0RF_0RD1LB_1RA1RG_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1715_18 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE0LF_0LD1RB_1LA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD0RF_1RE0RF_0RD1LB_1RA1RG_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LA_1RE1RG_1LF1RC_---0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0RA_1LE1LG_1RF1LC_---0RG_0RE0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_20 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_1LE0RE_1LA0LD_1RG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_1RE0LE_1RA0RD_1LG0LC_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_21 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LF_1RE1LA_1RB1RC_1RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0RF_1LE1RA_1LB1LC_1LB0RE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_22 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD---_0RE1RG_1RF1LA_1RG0RF_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD---_0LE1LG_1LF1RA_1LG0LF_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_23 : ~halts (TM_from_str "1RB1LC_0RC1LF_0LD0RA_1LE1LG_1RF0LE_0LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_0RD0LA_1RE1RG_1LF0RE_0RA0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1715_24 : ~halts (TM_from_str "1RB1LC_0RC1RC_1RD0RF_1RE1LG_1LA0LC_0LB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1LD0LF_1LE1RG_1RA0RC_0RB0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
