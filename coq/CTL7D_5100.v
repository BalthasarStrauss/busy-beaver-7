(* CTL7D_5100.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5100) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE0LD_1LB0LC_0RA---_1RA0RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE0RD_1RB0RC_0LA---_1LA0LG_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LG0LD_1LE0RB_1RA---_1LD0LB_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RG0RD_1RE0LB_1LA---_1RD0RB_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RC0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LC0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5100_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RA0LD_1LE0LG_0LB0RC_1RA---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0LA0RD_1RE0RG_0RB0LC_1LA---_0LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_04 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE1LD_0LB0LC_0RF1RA_0LG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LE1RD_0RB0RC_0LF1LA_0RG1LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RE1LD_0LB0LC_0RF1RA_1LG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LE1RD_0RB0RC_0LF1LA_1RG1LE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_06 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LB_1RE0LD_0RA0RG_0LE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RD0RB_1LE0RD_0LA0LG_0RE0LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_07 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LD0LB_1RE0LD_0RA0RG_0LF0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RD0RB_1LE0RD_0LA0LG_0RF0LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5100_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE0RB_0LC1RB_1LF0LE_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RE0LB_0RC1LB_1RF0RE_1LA0LG_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LD_1RA0LC_1LB0RB_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RD_1LA0RC_1RB0LB_1LG0LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5100_10 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LC0LD_1LE1LG_1RA---_0RF0RB_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RC0RD_1RE1RG_1LA---_0LF0LB_0RE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5100_11 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LD0LC_1LE0LA_0RA---_0LG1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RD0RC_1RE0RA_0LA---_0RG1LG_1LF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_12 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD---_1RE1RG_1LF1LA_0LB0LE_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD---_1LE1LG_1RF1RA_0RB0RE_0LD0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_13 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LC_1RE0RA_1LF1RC_0RG1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1LD0RC_1LE0LA_1RF1LC_0LG1RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0LE_1RF1LC_1LC0RF_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD0RE_1LF1RC_1RC0LF_1LG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5100_15 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1LE_1LF1RE_1LG0LC_0RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1RE_1RF1LE_1RG0RC_0LA1LF_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5100_16 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RB_1LE0LD_1RA0LB_0RG0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LB_1RE0RD_1LA0RB_0LG0LG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_17 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LE_1LC1RA_1LD0LC_0RB---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD0RE_1RC1LA_1RD0RC_0LB---_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_18 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_0RA1LC_0LC0RA_0RG1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_0LA1RC_0RC0LA_0LG1LE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_19 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_1RA0LC_1LC1LC_1RD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_1LA0RC_1RC1RC_1LD0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_20 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD0LG_1LF1LE_1RB1LD_1RA1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD0RG_1RF1RE_1LB1RD_1LA1LC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_21 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD0RF_0LA0RE_1LG1LC_1LE1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD0LF_0RA0LE_1RG1RC_1RE1LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5100_22 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0LF_1LE0RA_1RD1LE_1LC0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1LD0RF_1RE0LA_1LD1RE_1RC0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5100_23 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_0RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_0LG0LB_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5100_24 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_1LG0LB_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
