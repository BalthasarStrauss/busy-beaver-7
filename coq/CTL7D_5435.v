(* CTL7D_5435.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5435) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LC1LD_1LE1RG_1LA1RF_---0RG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RC1RD_1RE1LG_1RA1LF_---0LG_1RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_01 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD1RF_0RE0LB_1LE1RB_1RG---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD1LF_0LE0RB_1RE1LB_1LG---_0RG0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_02 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB---_1RF0LE_1LD0LA_1RG0RD_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB---_1LF0RE_1RD0RA_1LG0LD_1LC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_03 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LB_1LA1LC_0LA1RF_0RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RB_1RA1RC_0RA1LF_0LG---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_04 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LD0LD_0LE1LA_1RF1LG_0RB1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RD0RD_0RE1RA_1LF1RG_0LB1LC_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_05 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_1RE1LA_1RA1LC_---0RG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_1LE1RA_1LA1RC_---0LG_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_06 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_1RE1LA_1RA1LC_---0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_1LE1RA_1LA1RC_---0LG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RE_1RE1LA_1RA1LC_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LE_1LE1RA_1LA1RC_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_08 : ~halts (TM_from_str "1RB0LC_0RC1RC_1RD1RA_1RE0RG_1LF1LE_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1LD1LA_1LE0LG_1RF1RE_1LA0RE_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5435_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1LE0LE_0RF0RC_1LG0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1LE_1RE0RE_0LF0LC_1RG0LG_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_10 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA0RD_1LE1RB_0RB0LF_1RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA0LD_1RE1LB_0LB0RF_1LA1RG_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_11 : ~halts (TM_from_str "1RB0LC_1RC0LF_0RD0RB_0LE1LE_1LA---_0RA0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_0LD0LB_0RE1RE_1RA---_0LA0RG_1LA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_12 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA0RD_1RE0LA_1RG0RF_0RB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA0LD_1LE0RA_1LG0LF_0LB0LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_13 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA0RD_1RE0LA_1RG0RF_1LF0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA0LD_1LE0RA_1LG0LF_1RF0LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LE_0LC1LD_1RF1LD_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RE_0RC1RD_1LF1RD_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_15 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1RC_0LE0LB_0LF1RC_1LG1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1LC_0RE0RB_0RF1LC_1RG1LA_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_16 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LB1LD_1LE1LB_0RD1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RB1RD_1RE1RB_0LD1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RA_1LB1RF_---0LF_0RB1LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LA_1RB1LF_---0RF_0LB1RG_1RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_18 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RA_1LA1LC_1RC---_1RG1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF0LA_1RA1RC_1LC---_1LG1RF_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_19 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD---_1RE1RD_1LB0RD_0LA1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD---_1LE1LD_1RB0LD_0RA1RG_0RA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_20 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1LE_1LA0RB_1RG0LA_0RG---_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD1RE_1RA0LB_1LG0RA_0LG---_1LE1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_21 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RC_0RE0LE_0LF0LB_0RC---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LC_0LE0RE_0RF0RB_0LC---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1RD_0LF0LE_1LC0RA_1LE0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA1LD_0RF0RE_1RC0LA_1RE0RG_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5435_23 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RD1LC_0RA1RA_1RD1LF_0RG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_0LD1RC_0LA1LA_1LD1RF_0LG1LF_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5435_24 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LC_1LE0RB_1LA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1RC_1RE0LB_1RA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
