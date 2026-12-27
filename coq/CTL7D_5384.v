(* CTL7D_5384.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5384) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_00 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RD_0LF1RF_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LD_0RF1LF_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_01 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RG_0LF0LD_0RA1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LG_0RF0RD_0LA1RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_02 : ~halts (TM_from_str "1RB1RD_0RC1RB_0RD0RG_1LE1LE_1LF0LF_1LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_0LD0LG_1RE1RE_1RF0RF_1RA1RF_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_03 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1LF_---0RE_1RG1RA_0LB1LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1RF_---0LE_1LG1LA_0RB1RF_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_04 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RD1RG_---0RE_0RF0LE_1RA0RF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LD1LG_---0LE_0LF0RE_1LA0LF_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5384_05 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA1RA_1RE1RG_1RF---_1LB0LB_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA1LA_1LE1LG_1LF---_1RB0RB_1LG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5384_06 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RE1LD_0LC0RF_1RB1RA_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LE1RD_0RC0LF_1LB1LA_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5384_07 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RF_1RD0RA_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LF_1LD0LA_1LG1RC_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5384_08 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RE1LD_0LC0RF_1RE0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LE1RD_0RC0LF_1LE0LF_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LD0LB_1LA0LF_0RB0RG_0RC0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RD0RB_1RA0RF_0LB0LG_0LC0LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5384_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0RB_1LA1LE_---0LC_0RA0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RA0LB_1RA1RE_---0RC_0LA0RG_1LA1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD---_0RE0LD_1LC1RF_1LG0RG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD---_0LE0RD_1RC1LF_1RG0LG_0RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_12 : ~halts (TM_from_str "1RB1RD_1RC1LD_0LB1RF_---0LE_1LB1LE_1RE0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_0RB1LF_---0RE_1RB1RE_1LE0LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_13 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA1LD_1LC0LD_0RF0RA_1LB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_1LA1RD_1RC0RD_0LF0LA_1RB1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD0LB_1LA0LF_0RG1LB_0LE0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD0RB_1RA0RF_0LG1RB_0RE0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_15 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0RC_0RE0RG_1LE1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA0LC_0LE0LG_1RE1RF_0RA0RE_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5384_16 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1LG0RE_1LG0RF_0LE1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_1RG0LE_1RG0LF_0RE1LE_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_17 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_0RA1RD_1LD0LD_0RG1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_0LA1LD_1RD0RD_0LG1LF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_18 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_0RA1RD_1RD0RA_1RG1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_0LA1LD_1LD0LA_1LG1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5384_19 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_0RA1RD_0RG0RB_0LB1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD0RB_0LA1LD_0LG0LB_0RB1LB_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_1LE0LB_1RA0RG_0LA---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LG0RD_1RE0RB_1LA0LG_0RA---_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_21 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1LD_1LE0LB_0RA0LA_1LA---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RF1RD_1RE0RB_0LA0RA_1RA---_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_22 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA0LD_0RA1LB_---1RF_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LA0RD_0LA1RB_---1LF_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_23 : ~halts (TM_from_str "1RB1RE_1LC1LC_1LD1LC_0RA0LB_---1RF_1LG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1RD1RC_0LA0RB_---1LF_1RG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5384_24 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1RD_0LB1LD_---0RF_1RG1RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1LD_0RB1RD_---0LF_1LG1LA_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
