(* CTL7D_5330.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5330) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LB_0RF1LE_1LD0LC_---1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RB_0LF1RE_1RD0RC_---1LA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LG_0RF1LE_1LD0LC_---1RA_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RG_0LF1RE_1RD0RC_---1LA_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5330_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD0RB_1LD0LE_0LF1RC_0RA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_0RD0LB_1RD0RE_0RF1LC_0LA1RC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_1LE1RD_1LF0LC_1LG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_1RE1LD_1RF0RC_1RG---_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD0LB_0LE0LC_1RF0LC_1LG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD0RB_0RE0RC_1LF0RC_1RG---_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5330_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LB_1RB0RE_0RF0LC_---1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA0RB_1LB0LE_0LF0RC_---1RG_1RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LE0RD_1LF1LC_1LF0LD_0RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RE0LD_1RF1RC_1RF0RD_0LG1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LB_0RE0LD_1RF---_0RA1RC_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RB_0LE0RD_1LF---_0LA1LC_1LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_1LF1LE_---0LF_1RA1LC_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_1RF1RE_---0RF_1LA1RC_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5330_09 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LC1LD_0RE1LB_1RB1RE_---0LA_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1RC1RD_0LE1RB_1LB1LE_---0RA_------") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LA_1LA1LF_1LC1RE_---0LC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RA_1RA1RF_1RC1LE_---0RC_------") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_11 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LA_1RA1LF_1LC1RE_---0LC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RA_1LA1RF_1RC1LE_---0RC_------") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_12 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD0RF_0LE---_0LA1LF_1RG1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1LD0LF_0RE---_0RA1RF_1LG1RG_0RA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_13 : ~halts (TM_from_str "1RB1LA_1LA0LC_1LF0LD_1RE---_0RE0RC_0LF1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_1RF0RD_1LE---_0LE0LC_0RF1RG_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LA1RD_1RG1RE_1RC1LB_1RC1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RA1LD_1LG1LE_1LC1RB_1LC1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_15 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RG_---0LE_1RB1LF_1LG0LE_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0LG_---0RE_1LB1RF_1RG0RE_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5330_16 : ~halts (TM_from_str "1RB1LB_0LC0RG_---1LD_1RE1LA_1RF1LF_0LD0RE_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LG_---1RD_1LE1RA_1LF1RF_0RD0LE_0RG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_17 : ~halts (TM_from_str "1RB1LC_0LA---_1RD---_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD---_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1LB_---1RC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1RB_---1LC_------") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_19 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RE_---1RC_------") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LE_---1LC_------") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_20 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LE_1LC1RF_0LA1LA_---1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RE_1RC1LF_0RA1RA_---1LG_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_21 : ~halts (TM_from_str "1RB1LC_0LB1LA_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1RA_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_22 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LC_1RE---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RC_1LE---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_23 : ~halts (TM_from_str "1RB1LC_1LB1RA_0LC1LD_1LE0LD_1RF---_0RF0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LA_0RC1RD_1RE0RD_1LF---_0LF0LG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5330_24 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RB0RB_1RF0RG_0RC1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LB0LB_1LF0LG_0LC1LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
