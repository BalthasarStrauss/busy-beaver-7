(* CTL7D_4833.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4833) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_00 : ~halts (TM_from_str "1RB1RA_1LC---_1LE1RD_1RA1RC_0LG0LF_0RB0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RE1LD_1LA1LC_0RG0RF_0LB0RE_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_01 : ~halts (TM_from_str "1RB1RA_1LC0LA_1RE0LD_0LE0LB_1RA1RF_1RG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_1LE0RD_0RE0RB_1LA1LF_1LG---_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_02 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_1LD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_03 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LE0RD_---0LC_1LF1LC_0RA0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1RE0LD_---0RC_1RF1RC_0LA0LG_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA0LD_0RE0LG_1LF---_0LC0RA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA0RD_0LE0RG_1RF---_0RC0LA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4833_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1LE1LD_1LF0LC_1RG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG0RD_1RE1RD_1RF0RC_1LG---_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4833_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE0LA_1LF0LG_1RA---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE0RA_1RF0RG_1LA---_1RC0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_07 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RD0LC_1LE1RA_---1LF_0LG0LE_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LD0RC_1RE1LA_---1RF_0RG0RE_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_08 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RE0LD_0LC1LG_0RF1RG_0RA---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LE0RD_0RC1RG_0LF1LG_0LA---_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4833_09 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LB_1LE0LD_1LF1RC_1RB---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RB_1RE0RD_1RF1LC_1LB---_1RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_10 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG1RD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_11 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RB0LD_1RE0LC_1RF0RD_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LB0RD_1LE0RC_1LF0LD_1LA0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_12 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_1RF0LE_1LD0LD_1LD0RC_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LG_1LF0RE_1RD0RD_1RD0LC_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_13 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RB_1LE1RF_1LB0LB_1RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LB_1RE1LF_1RB0RB_1LG---_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0RF_1LE1LE_1LF0LD_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0LF_1RE1RE_1RF0RD_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_15 : ~halts (TM_from_str "1RB1RA_1RC1RD_1RD0LF_1RE0RG_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1LD0RF_1LE0LG_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4833_16 : ~halts (TM_from_str "1RB1RB_0LC0LB_1LE0LD_1LB0RG_0RF0LA_1RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0RB_1RE0RD_1RB0LG_0LF0RA_1LC1LG_1LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_17 : ~halts (TM_from_str "1RB1RB_0LC0LE_1RF1LD_0RB0LA_1LC---_1RG0RC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0RE_1LF1RD_0LB0RA_1RC---_1LG0LC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_18 : ~halts (TM_from_str "1RB1RB_0LC0RD_1RE1LD_1LC0LA_1RG0RF_---1RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LD_1LE1RD_1RC0RA_1LG0LF_---1LE_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_19 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0LF_0RE1LE_1RF1RA_1LG1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1LD0RF_0LE1RE_1LF1LA_1RG1RG_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4833_20 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0RG_1LE0LA_1LF0LE_1RA0LC_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1LD0LG_1RE0RA_1RF0RE_1LA0RC_0LD0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_21 : ~halts (TM_from_str "1RB1RB_1LC1LB_0RE0LD_1LA0LG_1LA0RF_1RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RB_0LE0RD_1RA0RG_1RA0LF_1LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_22 : ~halts (TM_from_str "1RB1RB_1LC1LB_1RE0LD_1LA0LG_1LA0RF_0RE1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RB_1LE0RD_1RA0RG_1RA0LF_0LE1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_23 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RB1LD_1LE1LG_1LA0LC_0LG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LB1RD_1RE1RG_1RA0RC_0RG1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4833_24 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LF0RA_1LD1LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RF0LA_1RD1RF_0RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
