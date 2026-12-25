(* CTL7D_127.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 127) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_00 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RE_1LF1LC_1RG0LC_1RA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LE_1RF1RC_1LG0RC_1LA0RA_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_01 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LB1RE_0LE0LB_0RF0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RB1LE_0RE0RB_0LF0LF_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1LF_0RD1RF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1RF_0LD1LF_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_03 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD0LB_1RE1RA_1RF0RE_0RG---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD0RB_1LE1LA_1LF0LE_0LG---_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_04 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD1LB_1LE1RD_1RA0RF_---0RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD1RB_1RE1LD_1LA0LF_---0LG_1LE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_05 : ~halts (TM_from_str "1RB1LC_0LA0RA_0LD0LA_1RD0RE_1LF1RE_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LA_0RD0RA_1LD0LE_1RF1LE_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LG_1RE1LA_1LE1RF_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD0RG_1LE1RA_1RE1LF_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LA_1LG1RE_1LA1RF_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RA_1RG1LE_1RA1LF_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_1RA0RE_1LF1RE_0LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_1LA0LE_1RF1LE_0RD0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_09 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_1RA0RE_1LF1RE_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_1LA0LE_1RF1LE_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_10 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_1RD0RE_1LF1RE_0LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_1LD0LE_1RF1LE_0RD0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0LA_1RD0RE_1LF1RE_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0RA_1LD0LE_1RF1LE_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_12 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LA_---0LB_1LF1RE_0LG0LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RA_---0RB_1RF1LE_0RG0RD_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RD0LA_---0LB_1LF1RE_0LG0LD_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1LD0RA_---0RB_1RF1LE_0RG0RD_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_14 : ~halts (TM_from_str "1RB1LC_0LA0RF_0RD0LA_---1LE_1LA1RG_0RF1RE_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_0LD0RA_---1RE_1RA1LG_0LF1LE_0LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_15 : ~halts (TM_from_str "1RB1LC_0LA1RC_1LD1RE_1RA0LB_0RF0LE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_1RD1LE_1LA0RB_0LF0RE_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_16 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1LD_1LE1RF_0RF0LF_1RG0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_0RA1RD_1RE1LF_0LF0RF_1LG0RE_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_17 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LD_0LB1LA_1RE1RF_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1LE1RD_0RB1RA_1LE1LF_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_127_18 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RD1LB_1RE0RF_0LF0RD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LD1RB_1LE0LF_0RF0LD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_127_19 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RD1LB_1RE0RF_1RA0RD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LD1RB_1LE0LF_1LA0LD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_20 : ~halts (TM_from_str "1RB1LC_0LC1RA_1LE1RD_0RB0LE_---0LF_1LA0LG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1RE1LD_0LB0RE_---0RF_1RA0RG_0LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_21 : ~halts (TM_from_str "1RB1LC_0LC1RA_1LE1RD_0RB0LE_---0LF_1LA1LG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1RE1LD_0LB0RE_---0RF_1RA1RG_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_127_22 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_0LC0RD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_0RC0LD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_127_23 : ~halts (TM_from_str "1RB1LC_0LC1RA_1RD1LB_1RE0RF_0RA0RD_1RG0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LA_1LD1RB_1LE0LF_0LA0LD_1LG0RD_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_127_24 : ~halts (TM_from_str "1RB1LC_0LC1RD_0LF1LA_0RE0RB_1RA0RG_1RE0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LD_0RF1RA_0LE0LB_1LA0LG_1LE0RC_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
