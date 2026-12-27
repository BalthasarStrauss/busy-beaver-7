(* CTL7D_4966.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4966) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_---1RE_1LC0LF_0LA1LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LB_---1LE_1RC0RF_0RA1RF_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LF1LE_---1LF_1LB1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RF1RE_---1RF_1RB1RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LA1LE_---1LF_0LD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RA1RE_---1RF_0RD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG1LE_---1LF_0LD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG1RE_---1RF_0RD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_04 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG1LE_---1LF_1RE0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG1RE_---1RF_1LE0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_05 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RB1LE_---0LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LB1RE_---0RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_06 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_0RF0RB_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_0LF0LB_1RG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_07 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_1RF0RB_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_1LF0LB_0LG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_1LA0LD_1RF0RG_1LE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_1RA0RD_1LF0LG_1RE---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LB_1LA0LD_1RF0RG_1LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1RB_1RA0RD_1LF0LG_1RG---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_10 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1RE_1LB1LD_0RB1RE_---1RA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD1LE_1RB1RD_0LB1LE_---1LA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_11 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD0RA_0RE0RB_0LE1LB_---1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD0LA_0LE0LB_0RE1RB_---1RA_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_12 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LE_0RF1LE_1LA1LC_1RB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RE_0LF1RE_1RA1RC_1LB1LA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_13 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RF_0LF1LE_---0LD_1RG0LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LF_0RF1RE_---0RD_1LG0RA_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_14 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LG_1LE1LB_1RA1LC_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_0RD1RG_1RE1RB_1LA1RC_1RD0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4966_15 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1LC_1LE0LF_1RA0LD_1LG---_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1RC_1RE0RF_1LA0RD_1RG---_0RC0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_16 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LC_1RE0LA_0LA1RF_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RC_1LE0RA_0RA1LF_1LE0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LA1LD_1RE1LB_---0RF_1LG1RF_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_0RA1RD_1LE1RB_---0LF_1RG1LF_0RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_18 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RD0LC_1RE1RG_1LF1RD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LD0RC_1LE1LG_1RF1LD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_19 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RD1LB_1LF1LB_0RG0LD_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LD1RB_1RF1RB_0LG0RD_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_20 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RD1LB_1LF1LB_1RG0LD_1RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LD1RB_1RF1RB_1LG0RD_1LA0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_21 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LC_1LE0LG_1RA0LA_0LA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RD0RC_1RE0RG_1LA0RA_0RA1RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4966_22 : ~halts (TM_from_str "1RB0RA_1LC0RG_---0LD_1LE0LB_1LF0LD_1RD0LE_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_---0RD_1RE0RB_1RF0RD_1LD0RE_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_23 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RE1RD_---0LB_0LF1LF_1RG0LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LE1LD_---0RB_0RF1RF_1LG0RC_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4966_24 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA1RD_---0LB_0LF1LC_1RF1LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_1LA1LD_---0RB_0RF1RC_1LF1RG_0RB1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
