(* CTL7D_3113.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3113) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_00 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0RD_1LE1RA_1LA0LC_1LG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0LD_1RE1LA_1RA0RC_1RG0RB_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RA_1LE0LC_1RA1LD_1LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LA_1RE0RC_1LA1RD_1RA1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD---_1RE1LD_1LF1RG_0RE0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD---_1LE1RD_1RF1LG_0LE0RD_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RC_1RE---_1RF0LA_1LA0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LC_1LE---_1LF0RA_1RA0RG_0RE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RB_1RE1LA_1LD---_1LA0LA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LB_1LE1RA_1RD---_1RA0RA_0LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_0LE0LF_0LA1RF_1LA0RD_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_0RE0RF_0RA1LF_1RA0LD_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LF_0LE1LA_1RC1RF_0LC---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RF_0RE1RA_1LC1LF_0RC---_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_07 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD1LC_1LE0RC_1LA0RB_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1LD1RC_1RE0LC_1RA0LB_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RG_0LE1LA_1RB1LE_---0LD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LG_0RE1RA_1LB1RE_---0RD_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_09 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RG_0LE1LA_1RB1LE_---1LC_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LG_0RE1RA_1LB1RE_---1RC_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_0RD1LA_1LE0RA_1LF1RE_1LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0LD1RA_1RE0LA_1RF1LE_1RB1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_11 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LA0LB_0LC1RE_0RD0RA_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1RA0RB_0RC1LE_0LD0LA_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0RD_0RF1RC_1LF0LE_1LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0LD_0LF1LC_1RF0RE_1RA1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3113_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_0LC1LD_1RA1LF_0RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_0RC1RD_1LA1RF_0LA1RG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA---_1LG0LD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LB_0LB1RA_1RA---_1RG0RD_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_15 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1LB_0LC0RE_0LD1RA_---0RB_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1RB_0RC0LE_0RD1LA_---0LB_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_16 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0LC_1LE0LG_1RF---_1LG1RE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD0RC_1RE0RG_1LF---_1RG1LE_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_17 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LE0RB_0LC1RB_0RA1LF_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RE0LB_0RC1LB_0LA1RF_0RA0RG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_18 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1RD_0RC1LB_0RG1LF_1LD1LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1LD_0LC1RB_0LG1RF_1RD1RA_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_19 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA1LD_0RE0LC_1LC1RD_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA1RD_0LE0RC_1RC1LD_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3113_20 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LF1LD_1RE0LA_1LB0RC_0RD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RF1RD_1LE0RA_1RB0LC_0LD1RF_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_21 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LD_1LE0RE_1RG1LF_1RA0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RD_1RE0LE_1LG1RF_1LA0RE_1LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_22 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD---_0RE1RD_1LF0RA_1LG1RE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RD---_0LE1LD_1RF0LA_1RG1LE_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1RE1RB_1LF1RG_1LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1LE1LB_1RF1LG_1RA0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3113_24 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0LC_1LA1RE_1RD0RA_---1LG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0RC_1RA1LE_1LD0LA_---1RG_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
