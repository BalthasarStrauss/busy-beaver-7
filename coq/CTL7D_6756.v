(* CTL7D_6756.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6756) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_00 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1LA_1LC0RE_---0RF_0RG0LD_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA1RA_1RC0LE_---0LF_0LG0RD_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_1LC0RE_---0RF_0RC0LD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_1RC0LE_---0LF_0LC0RD_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_0RA1RE_1RG0LF_0LG1LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD---_0LA1LE_1LG0RF_0RG1RF_0LA1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0LG_1LE0RE_0LA1LF_1RD1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD0RG_1RE0LE_0RA1RF_1LD1RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RE_1RE1RA_1LF1RE_0LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LE_1LE1LA_1RF1LE_0RG0RB_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_05 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0RE_1RE1RA_1LF1RE_0LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD0LE_1LE1LA_1RF1LE_0RG0RB_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_06 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LC1LA_0RC0LE_0LD1RF_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RC1RA_0LC0RE_0RD1LF_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_07 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LD1LB_0RF0RC_1LD0LC_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RD1RB_0LF0LC_1RD0RC_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_08 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_---0RF_0RC1LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_---0LF_0LC1RG_0LG0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_09 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_0RG0RF_0RC1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_0LG0LF_0LC1RE_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_10 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0LE_0RF1RE_---0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0RE_0LF1LE_---0LG_0LC0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_11 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LG0RE_---0RF_0RC0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RG0LE_---0LF_0LC0RD_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_12 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RE0LA_---0RF_0RC0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LE0RA_---0LF_0LC0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_13 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LC1LA_0LF0RE_---0RF_0RC0LD_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RC1RA_0RF0LE_---0LF_0LC0RD_1LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_14 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD1RC_1LD1LA_0LG0RF_---0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD1LC_1RD1RA_0RG0LF_---0LG_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_15 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LB1RD_1RC0RA_1RG0LF_1LD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_1RB1LD_1LC0LA_1LG0RF_1RD1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_16 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD0RE_1LB0LE_1RA0RF_0LF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD0LE_1RB0RE_1LA0LF_0RF0LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6756_17 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD0LF_1LA1LF_---0LF_1LG0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_1RD0RF_1RA1RF_---0RF_1RG0LA_1RC1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_18 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0LA_1RE1RB_1LB0RD_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0RA_1LE1LB_1RB0LD_1RG0RC_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_19 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD---_1LE0LC_0LG1LF_0RB0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD---_1RE0RC_0RG1RF_0LB0LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_20 : ~halts (TM_from_str "1RB1RE_1LB1LC_1RD1RC_1LD1LA_0LG0RF_---0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1LD1LC_1RD1RA_0RG0LF_---0LG_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_21 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LB_0RE0LG_0RA1LF_---0RG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RD1RB_0LE0RG_0LA1RF_---0LG_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_22 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0LG0RA_1RA0RF_1LE1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_0RG0LA_1LA0LF_1RE1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6756_23 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RD0RC_1LB0RC_1LA1LF_0LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LD0LC_1RB0LC_1RA1RF_0RG1RE_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6756_24 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD1LB_---0RA_1RA0RF_1LE1RA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD1RB_---0LA_1LA0LF_1RE1LA_0RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
