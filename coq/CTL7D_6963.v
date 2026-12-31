(* CTL7D_6963.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6963) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_00 : ~halts (TM_from_str "1RB1LE_0LC1LG_0LD1LC_1RE---_1RF0RE_1RA0LB_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RG_0RD1RC_1LE---_1LF0LE_1LA0RB_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_01 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1RE0LE_1RF1LD_1LA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1LE0RE_1LF1RD_1RA0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_02 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1RB0LF_1LG0LB_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1LB0RF_1RG0RB_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0LF_0RE---_1RC1RG_1RE1LA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0RF_0LE---_1LC1LG_1LE1RA_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0LB_0LF1LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0RB_0RF1RG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RF_0LA1RA_1RB0LB_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LF_0RA1LA_1LB0RB_0LG1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_06 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LD1RC_1RF0LE_0LD0LC_0RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1RD1LC_1LF0RE_0RD0RC_0LE0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_07 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LB_1LE0LG_1LA1LE_0LE0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RB_1RE0RG_1RA1RE_0RE0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_08 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1LE_1LE0RB_1LF0LA_0RD0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1RE_1RE0LB_1RF0RA_0LD0RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6963_09 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RC_1LE---_1LA0LB_1LA0RF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0LC_1RE---_1RA0RB_1RA0LF_0RC0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RG0LD_1LE1RD_0RF0LB_---1RC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LG0RD_1RE1LD_0LF0RB_---1LC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_11 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_---0RE_---0RF_0RB0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_---0LE_---0LF_0LB0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_12 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LE0RE_0RG0RF_0RB0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RE0LE_0LG0LF_0LB0RD_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_13 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_14 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1RC_1RB1LE_1RA1RF_1RE0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1LC_1LB1RE_1LA1LF_1LE0RG_---0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_15 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RE0LA_1LB0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LE0RA_1RB0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_16 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RD1LD_1RA1LE_1RE0RF_0RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LD1RD_1LA1RE_1LE0LF_0LA0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6963_17 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RG1RE_0RF0LB_1LG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LG1LE_0LF0RB_1RG---_0LA1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_18 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LC1LD_1RE1RB_1RC0LA_---0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RC1RD_1LE1LB_1LC0RA_---0LG_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_19 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_---0RF_0RC0LD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_---0LF_0LC0RD_0RA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_20 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RD1LB_1RB0RE_0RF0LC_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LD1RB_1LB0LE_0LF0RC_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6963_21 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LD_1RA0LC_1LG0RC_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RD_1LA0RC_1RG0LC_0LD1LG_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_22 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LB0LD_1LE1LA_1RA0LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RB0RD_1RE1RA_1LA0RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_23 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LD_1LE1LA_1LF0LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RD_1RE1RA_1RF0RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6963_24 : ~halts (TM_from_str "1RB1RF_1RC1RB_1RD1RF_0RE1LA_1LE0LF_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1LD1LF_0LE1RA_1RE0RF_0LG0RD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
