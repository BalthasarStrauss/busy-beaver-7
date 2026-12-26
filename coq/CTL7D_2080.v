(* CTL7D_2080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2080) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RA1LD_1RB1LC_1RB1RD_---0LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LA1RD_1LB1RC_1LB1LD_---0RG_1LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_01 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RA0LD_1LE---_1RA0LF_0LC0RG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0LA0RD_1RE---_1LA0RF_0RC0LG_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_02 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RD1LA_0LB1RE_0RD1RB_0LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_0LD1RA_0RB1LE_0LD1LB_0RG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RE0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LE0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_04 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LD0RD_---1RE_1RF0RB_1LA1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RD0LD_---1LE_1LF0LB_1RA1LG_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_---1RB_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_---1LB_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_06 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LF_1RE0RC_1LC1RB_1LG0LA_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RF_1LE0LC_1RC1LB_1RG0RA_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1LE0LA_0RD0LB_1LF1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LG_1RE0RA_0LD0RB_1RF1RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0LC_0LE1LA_1LA---_0RC0LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0RC_0RE1RA_1RA---_0LC0RG_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1LD_1LE0RF_1LA---_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD1RD_1RE0LF_1RA---_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0LE_1LE0LD_0LC0RA_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0RE_1RE0RD_0RC0LA_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LD_0LB0LE_0LF0RF_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RD_0RB0RE_0RF0LF_1LA0RC_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1LD_1LE0LC_0RA0LD_1RF0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1RD_1RE0RC_0LA0RD_1LF0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_13 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0LG_1RE1LD_1LB0RD_1RG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0RG_1LE1RD_1RB0LD_1LG0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_14 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_0LG0LE_1LA1RC_0LE0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_0RG0RE_1RA1LC_0RE0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_15 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_0RE1LD_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_0LE1RD_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_16 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD---_1LE1LB_1RA0LA_1RG0LE_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD---_1RE1RB_1LA0RA_1LG0RE_0LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LF_0RE0LG_1LF---_1LA0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RF_0LE0RG_1RF---_1RA0RD_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_18 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD0RE_1RE0RG_0RF1LA_0LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD0LE_1LE0LG_0LF1RA_0RG---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_19 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0LC_0RE0RC_1LF0RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LD0RC_0LE0LC_1RF0LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_20 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LF0RD_1LA0LG_0RC1LA_1LD---_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_0RF0LD_1RA0RG_0LC1RA_1RD---_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_21 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE1RA_1LC1LF_1LD1LE_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE1LA_1RC1RF_1RD1RE_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2080_22 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD0LE_1LC0LE_1LA1LF_0RG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0RD0RE_1RC0RE_1RA1RF_0LG---_0LD0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_23 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0RA_1RB0LF_1RC0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0LA_1LB0RF_1LC0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2080_24 : ~halts (TM_from_str "1RB1LG_0RC1LA_0RD---_1LE0LA_1RF1LE_1LB0RE_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_0LD---_1RE0RA_1LF1RE_1RB0LE_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
