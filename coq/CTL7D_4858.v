(* CTL7D_4858.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4858) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_1LE1LD_1LA0LE_1LE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_1RE1RD_1RA0RE_1RE1RG_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_01 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD1RA_---1LE_0LF1LE_1RG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD1LA_---1RE_0RF1RE_1LG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1LE0RG_1LF0LB_0LB0RA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1RE0LG_1RF0RB_0RB0LA_1LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_1RB1LE_---0LF_1RA0LA_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LA_1LB1RE_---0RF_1LA0RA_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_1LA0RE_0RB1LC_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_1RA0LE_0LB1RC_1RG0RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RG_1LE1RB_1RF1LF_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1LG_1RE1LB_1LF1RF_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1LE_0LA0LC_1LC1RA_---0RA_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1RE_0RA0RC_1RC1LA_---0LA_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_07 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0RD_0LB1RA_1LF0LF_1RC1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LE0LD_0RB1LA_1RF0RF_1LC1RG_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_08 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LF_1LB1RA_0LG0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RF_1RB1LA_0RG0RG_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_09 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LF_1LB1RA_0LG0RD_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RF_1RB1LA_0RG0LD_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_10 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LE1LD_1LC1LE_1RF---_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_0RE1RD_1RC1RE_1LF---_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_11 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE0LA_0RA0LF_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1RC_0RE0RA_0LA0RF_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_12 : ~halts (TM_from_str "1RB0LG_0LC1RB_---0RD_1RE1LA_0LF0RB_1LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_---0LD_1LE1RA_0RF0LB_1RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_13 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RB1LD_0RE0LE_1LF1RE_---1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LB1RD_0LE0RE_1RF1LE_---1RA_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1RD_0RB1LE_1LD0RD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1LD_0LB1RE_1RD0LD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_15 : ~halts (TM_from_str "1RB0LG_0RC1LB_0LD0RF_1LE1LC_1LA1LD_1RA1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_0RD0LF_1RE1RC_1RA1RD_1LA1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_16 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD0LB_0LE0RC_1LF1LG_1LA---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_0LD0RB_0RE0LC_1RF1RG_1RA---_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_17 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC0RD_0RB1LE_1LD1LD_---1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC0LD_0LB1RE_1RD1RD_---1LA_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4858_18 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD0RG_1RE---_1LF1LB_1LA0LE_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD0LG_1LE---_1RF1RB_1RA0RE_0RD1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4858_19 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RF0RD_0LE1RE_1RC---_1LA0RC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LF0LD_0RE1LE_1LC---_1RA0LC_0RA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4858_20 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0LC_1RE0LA_1LA1RF_1RE---_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0RC_1LE0RA_1RA1LF_1LE---_0LE0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_21 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD1RD_0LD1RE_1LF0RC_---0LA_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD1LD_0RD1LE_1RF0LC_---0RA_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_22 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG0LD_0RE---_0RF0RB_1LG1RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG0RD_0LE---_0LF0LB_1RG1LE_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_23 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG1RD_0RE0LE_0LA1RF_1RC---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG1LD_0LE0RE_0RA1LF_1LC---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4858_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_1RE1LD_1LA0LF_---1RB_0LA1LD_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1LE1RD_1RA0RF_---1LB_0RA1RD_0LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
