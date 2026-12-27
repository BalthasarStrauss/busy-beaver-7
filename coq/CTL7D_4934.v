(* CTL7D_4934.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4934) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1LE1LA_1LA0RA_0LC1LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_---1RD_1RE1RA_1RA0LA_0RC1RG_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA1RE_1RC0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA1RD_0LA1LE_1LC0RC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4934_02 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LD0LC_1RE1LG_1LA---_0RB0RE_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0RD0RC_1LE1RG_1RA---_0LB0LE_0LG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_03 : ~halts (TM_from_str "1RB1LF_1LC1RF_1LA1LD_0RE0RB_0LC1LE_0LG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_1RA1RD_0LE0LB_0RC1RE_0RG1LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_04 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RD_1LE1RG_0LF0LA_0LA0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LD_1RE1LG_0RF0RA_0RA0RG_1RF0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LD0RB_0LG1LE_1LB1LA_0LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0RD0LB_0RG1RE_1RB1RA_0RA1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_06 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD---_1LE1RD_1LB1LA_0RB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD---_1RE1LD_1RB1RA_0LB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_07 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD0RE_0RA1LE_0RG1RA_---0LD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD0LE_0LA1RE_0LG1LA_---0RD_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1LG_1LE0RC_0LA---_1RC1LD_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1RG_1RE0LC_0RA---_1LC1RD_0RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_09 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RF_1LE1RB_0LA---_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LF_1RE1LB_0RA---_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RA_1RE0LD_0RF1LA_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LA_1LE0RD_0LF1RA_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RF_0LF1LE_1RA1LE_1RE1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0LF_0RF1RE_1LA1RE_1LE1RB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD---_1LE0LD_1LA1LD_1RB1LC_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD---_1RE0RD_1RA1RD_1LB1RC_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RG_---0LE_1LF1LF_1LA0LC_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LG_---0RE_1RF1RF_1RA0RC_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_14 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0LB_1RE1RF_1LA1RG_1RC0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0RB_1LE1LF_1RA1LG_1LC0RA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_15 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_1LB1RD_1LB0LA_0RB0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_1RB1LD_1RB0RA_0LB0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_16 : ~halts (TM_from_str "1RB1LG_0LC0LE_---1LD_1LA1RE_0RC1RF_0RF1RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_---1RD_1RA1LE_0LC1LF_0LF1LD_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_17 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RF1LD_1LA1RA_0LB1LB_1RC---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_0LF1RD_1RA1LA_0RB1RB_1LC---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_18 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RF1LD_1LA1RD_0LB1LB_1RC---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_0LF1RD_1RA1LD_0RB1RB_1LC---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_19 : ~halts (TM_from_str "1RB1LG_0LC0RF_---1RD_0RE1RA_1LE0LF_1RG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_---1LD_0LE1LA_1RE0RF_1LG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_20 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD1LC_0LE0LA_1RF0LA_1RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LF_1RD1RC_0RE0RA_1LF0RA_1LB0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_21 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RD_1LE1RC_1RD0LF_1LA0LA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LD_1RE1LC_1LD0RF_1RA0RA_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_22 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1LB1RC_0LD1LF_1LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1RB1LC_0RD1RF_1RD1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4934_23 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LA_1LB1RC_1RD1LF_1LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RA_1RB1LC_1LD1RF_1RD1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4934_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1LE_0RE1RA_1LF0LB_0RA---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD1RE_0LE1LA_1RF0RB_0LA---_1RD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
