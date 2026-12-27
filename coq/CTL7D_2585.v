(* CTL7D_2585.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2585) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RG_1RE0LE_0RF0LD_0LA---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD0LG_1LE0RE_0LF0RD_0RA---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_01 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RF_1RA0LE_0RC0LD_0LF0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LF_1LA0RE_0LC0RD_0RF0LD_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2585_02 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB1RE_0RF0LA_1RG0LB_---0LC_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB1LE_0LF0RA_1LG0RB_---0RC_0LF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_03 : ~halts (TM_from_str "1RB1RC_1RC1LG_0RD1LF_0LE1RA_1LC0LA_0LB0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_0LD1RF_0RE1LA_1RC0RA_0RB0RE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RE_1RA1LE_1RA1RF_0RG0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LE_1LA1RE_1LA1LF_0LG0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_05 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RE0LE_1RB0LD_1RA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LE0RE_1LB0RD_1LA1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_06 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LD1RC_0RF0LE_1LB0LG_0RA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1RD1LC_0LF0RE_1RB0RG_0LA1RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_07 : ~halts (TM_from_str "1RB1RD_0LC1LF_1LD1LC_0LE0LG_0RA1RE_---0RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_1RD1RC_0RE0RG_0LA1LE_---0LE_0RC1RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_08 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1LB1RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1RB1LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_09 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0LA_1LE0RB_1LA0LC_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD0RA_1RE0LB_1RA0RC_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RG0RD_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_11 : ~halts (TM_from_str "1RB1RD_0RC1RF_1RD1LA_1LE1RA_0LA0LE_0RB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1LD1RA_1RE1LA_0RA0RE_0LB1LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_12 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_1RE0LC_0RF---_0RG0LD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RA_1LE0RC_0LF---_0LG0RD_1LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_---0LD_1LA1LF_1RA0LF_1LE1RG_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_---0RD_1RA1RF_1LA0RF_1RE1LG_0RG0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB1LD_1LA0LC_1RA0RF_1RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB1RD_1RA0RC_1LA0LF_1LG0RE_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_15 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE0LD_0RB0LC_1LF0LA_0RG---_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE0RD_0LB0RC_1RF0RA_0LG---_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_16 : ~halts (TM_from_str "1RB1RD_1LC1LA_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_0RF1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_0LF1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_18 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LB_1RE0RG_1RC1RE_0LC1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA0RB_1LE0LG_1LC1LE_0RC1RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_19 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LE0RA_0LD0RC_0LF---_1LG0LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RE0LA_0RD0LC_0RF---_1RG0RA_1LB1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_20 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_1RG0LB_1RB0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_1LG0RB_1LB0LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_21 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_0LE0LF_1RE0RF_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RC_0RE0RF_1LE0LF_1LA0RD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_22 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF1LD_1RA0LE_1LC0LF_1RB0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RF1RD_1LA0RE_1RC0RF_1LB0LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_23 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LD0RF_1RE1LD_1LB0LE_1RG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RD0LF_1LE1RD_1RB0RE_1LG0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2585_24 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RB_0RE0RA_1LF---_1LB1LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LB_0LE0LA_1RF---_1RB1RG_0LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
