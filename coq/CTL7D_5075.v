(* CTL7D_5075.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5075) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_00 : ~halts (TM_from_str "1RB1LC_1LB0LC_1LD0LA_0RE1RF_1LA1RD_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1RD0RA_0LE1LF_1RA1LD_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_01 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RE1LD_1RB---_1LF0RG_1LA0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LE1RD_1LB---_1RF0LG_1RA0RE_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LE0LD_1LA0LG_1RF0RC_1RB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RE0RD_1RA0RG_1LF0LC_1LB0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RA1LD_0LC1LF_0RD1RB_1LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LA1RD_0RC1RF_0LD1LB_1RA1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_04 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA1LD_1RE0LC_---0RD_1RB1RG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA1RD_1LE0RC_---0LD_1LB1LG_0RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_05 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RD0LB_---1RE_1RF0LE_0RA0LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_0LD0RB_---1LE_1LF0RE_0LA0RD_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_06 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1LG---_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_07 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RD_0LE1LC_1RF0LF_0RG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0RD0LD_0RE1RC_1LF0RF_0LG0RD_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RE_0LE0LD_1LF1RG_1RA0LF_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LE_0RE0RD_1RF1LG_1LA0RF_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_09 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1LA_---0LE_1LF1RB_1LG1LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD1RA_---0RE_1RF1LB_1RG1RA_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5075_10 : ~halts (TM_from_str "1RB1LD_0LC0LB_1RE0LD_1LB0RE_1RF1RG_1LA1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RB_1LE0RD_1RB0LE_1LF1LG_1RA1LE_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RC_0LE0LA_1LC1LE_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LC_0RE0RA_1RC1RE_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_12 : ~halts (TM_from_str "1RB1LD_0LC1RB_0RA1LC_1RE0LE_0RG1LF_---0LD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LB_0LA1RC_1LE0RE_0LG1RF_---0RD_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_13 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LA1RC_1LE0LA_1RB1RE_0RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1RA1LC_1RE0RA_1LB1LE_0LG0LC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_14 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LA1RC_1LE0LA_0LF0RG_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RA1LC_1RE0RA_0RF0LG_0LA1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_15 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LA1RC_1LE0LA_0RE0LF_1LC1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RA1LC_1RE0RA_0LE0RF_1RC1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_16 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LF_1RE0RG_1LC1LE_0LG0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RF_1LE0LG_1RC1RE_0RG0LD_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_17 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RD_1LE1RD_0RG0LF_0LA1LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LD_1RE1LD_0LG0RF_0RA1RF_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_18 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RC_1LE0LA_1RF1RG_---0RE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LC_1RE0RA_1LF1LG_---0LE_1LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RA_0LE0RA_1LF1LC_0LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC1LA_0RE0LA_1RF1RC_0RG---_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_20 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RF1RA_1RG0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LF1LA_1LG0LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5075_21 : ~halts (TM_from_str "1RB1LD_0RC1RD_1RD0LA_1LE0RB_0LF0LD_0RC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1LD0RA_1RE0LB_0RF0RD_0LC0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5075_22 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LC_1RE1LG_1LB0RF_1LA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RC_1LE1RG_1RB0LF_1RA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5075_23 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LC_1RE1LG_1LB1RF_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RC_1LE1RG_1RB1LF_0LA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5075_24 : ~halts (TM_from_str "1RB1LD_1LC0RA_0LD0LC_1RE1LG_1RF1RF_0RA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_0RD0RC_1LE1RG_1LF1LF_0LA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
