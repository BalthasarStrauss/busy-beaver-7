(* CTL7D_4301.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4301) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_00 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0RA_1RE0LB_1RF1RA_1RG---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0LA_1LE0RB_1LF1LA_1LG---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4301_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RG_1LA0LD_1RF1LC_1LE---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LG_1RA0RD_1LF1RC_1RE---_1LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_02 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RB_0LE0LD_1RE0RC_---1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LB_0RE0RD_1LE0LC_---1LA_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_03 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD1LE_1LE1LB_1RA1LC_1LD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_0RD1RE_1RE1RB_1LA1RC_1RD0RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_04 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD---_0LE1RG_0LB1LE_0LD0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD---_0RE1LG_0RB1RE_0RD0RF_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4301_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4301_06 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RE1RD_1RA0LB_0LF1LD_1RA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RE_0LE1LD_1LA0RB_0RF1RD_1LA1RG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4301_07 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0RB_1RF1RD_0LA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0LB_1LF1LD_0RA1LG_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4301_08 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LD0LC_1RE0RG_1LB1RD_0LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1RD0RC_1LE0LG_1RB1LD_0RA1LF_---1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4301_09 : ~halts (TM_from_str "1RB0RA_1LC1LG_---0LD_1LE0LD_1RF0RB_1LG1RE_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_---0RD_1RE0RD_1LF0LB_1RG1LE_0RA1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_10 : ~halts (TM_from_str "1RB0RA_1RC1RE_0LD0LC_0LE1LB_0RG1LF_---1LB_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_0RD0RC_0RE1RB_0LG1RF_---1RB_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_11 : ~halts (TM_from_str "1RB0RA_1RC1RE_0LD0LC_0LE1RD_0RG1LF_---1LB_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_0RD0RC_0RE1LD_0LG1RF_---1RB_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_0LD0LC_0LF1LE_---1LB_0RG1LE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_0RD0RC_0RF1RE_---1RB_0LG1RE_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LD_0RE0LF_---1RB_0LA0LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RD_0LE0RF_---1LB_0RA0RG_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_14 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0LE0RA_1LF1LE_1RC0LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0RE0LA_1RF1RE_1LC0RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_15 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE0RD_1LB0LB_1RA0RA_1LG1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE0LD_1RB0RB_1LA0LA_1RG1RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_16 : ~halts (TM_from_str "1RB0RC_0LC1RB_1RD1LC_1RG1LE_---0LF_0RB0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LB_1LD1RC_1LG1RE_---0RF_0LB0RD_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_17 : ~halts (TM_from_str "1RB0RC_0RC0LD_0RD0RG_1LD0LE_0LA1RF_0RA---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_0LD0LG_1RD0RE_0RA1LF_0LA---_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_18 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD1RA_0LD1LE_0LF0RG_1RB1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD1LA_0RD1RE_0RF0LG_1LB1LC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_19 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD0LG_0LE---_1RA1LF_1LE1RC_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD0RG_0RE---_1LA1RF_1RE1LC_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_20 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_1RA1RE_1RF0RB_---0LA_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_1LA1LE_1LF0LB_---0RA_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_21 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LF0LD_1LE1LG_1LA1LD_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RF0RD_1RE1RG_1RA1RD_0LG---_0RC1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1RA_0LE0LF_---1LF_1LG0RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1LA_0RE0RF_---1RF_1RG0LD_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4301_23 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RF1LD_0LE1LA_1LA0LG_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LF1RD_0RE1RA_1RA0RG_1LA0LE_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4301_24 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RC0LD_1LB1RE_0RA1LB_0LG1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LC0RD_1RB1LE_0LA1RB_0RG1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
