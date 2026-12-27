(* CTL7D_4937.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4937) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RD0LC_1RE1RG_1LF1RD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LD0RC_1LE1LG_1RF1LD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4937_01 : ~halts (TM_from_str "1RB1RA_1LC1LD_1RD0LB_1LE0RA_1LF0LG_---0RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RD_1LD0RB_1RE0LA_1RF0RG_---0LA_0RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4937_02 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RD0LB_1RA1RE_1RD---_1LG0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0LD0RB_1LA1LE_1LD---_1RG0LA_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_03 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_1LE0LA_1LA0LG_1LG1RD_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0RD_1RE0RA_1RA0RG_1RG1LD_0RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_04 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE0LD_0RB0LA_1LA---_1LG1RD_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RE0RD_0LB0RA_1RA---_1RG1LD_0LD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_05 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0RB_1RG0LE_1LF0RE_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD0LB_1LG0RE_1RF0LE_0RD0RC_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_06 : ~halts (TM_from_str "1RB1RA_1RC0LA_1LD0RB_1RG0LE_1LF0RE_0LD0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1RD0LB_1LG0RE_1RF0LE_0RD0RC_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_07 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0RB_1RE---_1LF1RC_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD0LB_1LE---_1RF1LC_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_08 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RB_1LE1RF_1LB0LB_1RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LB_1RE1LF_1RB0RB_1LG---_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_09 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD1LC_1LA1LE_1RC1LD_0RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_0RD1RC_1RA1RE_1LC1RD_0LG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_10 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE0LA_0LF0LE_1LA1LF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD---_1RE0RA_0RF0RE_1RA1RF_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_11 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD---_1LE0LA_0LF0LE_1LA1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD---_1RE0RA_0RF0RE_1RA1RF_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_12 : ~halts (TM_from_str "1RB1RB_0RC1RG_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_13 : ~halts (TM_from_str "1RB1RB_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LD0LB_0RE---_1RF0LE_1LG0RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RD0RB_0LE---_1LF0RE_1RG0LE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_15 : ~halts (TM_from_str "1RB1RB_1LC1LB_0RE0LD_1LA0LG_1LB0RF_1RE1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RB_0LE0RD_1RA0RG_1RB0LF_1LE1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_16 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RF1LD_1RA0LC_1RA0LD_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1LF1RD_1LA0RC_1LA0RD_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_17 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0RB_1LF0LE_1LG1RD_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0LB_1RF0RE_1RG1LD_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_18 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LG_1LE1LD_0RF1LC_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RG_1RE1RD_0LF1RC_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_19 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_0RF1LC_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_0LF1RC_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_20 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG---_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_21 : ~halts (TM_from_str "1RB1RC_0LA1RA_1LD0RG_0LE0LC_0RF---_1RG0LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LA_1RD0LG_0RE0RC_0LF---_1LG0RF_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4937_22 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LF_0LF0RA_0LG1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RF_0RF0LA_0RG1RG_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4937_23 : ~halts (TM_from_str "1RB1RC_0LC0LB_1RE0LD_1LB0RE_1RF---_0RG0LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RB_1LE0RD_1RB0LE_1LF---_0LG0RA_1RB1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4937_24 : ~halts (TM_from_str "1RB1RC_0LC0LD_1RA0RD_1LE0RG_0LF0LE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RD_1LA0LD_1RE0LG_0RF0RE_1LG0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
