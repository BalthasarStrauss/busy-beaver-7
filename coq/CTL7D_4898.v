(* CTL7D_4898.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4898) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_1LB1RE_0RF0RD_---0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RA_1RB1LE_0LF0LD_---0LG_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LD_1LE1LC_0RF1RA_1RG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RD_1RE1RC_0LF1LA_1LG1LE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LD_1RE1LC_0RF1LA_1RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RD_1LE1RC_0LF1RA_1LG1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_03 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LD1LD_1RE1LC_0RF1RA_1LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RD1RD_1LE1RC_0LF1LA_1RG0LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4898_04 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_0RB1LE_1RG0LB_0RA0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1LD_0LB1RE_1LG0RB_0LA0LE_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4898_05 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA1RD_0RB1LE_1RG0LB_0RA0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA1LD_0LB1RE_1LG0RB_0LA0LE_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_06 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_07 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF1RA_---1RE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF1LA_---1LE_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_08 : ~halts (TM_from_str "1RB0LC_1LC1RG_0RA1LD_0LE0LA_0RF1LF_1LA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0LA1RD_0RE0RA_0LF1RF_1RA1LF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_09 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RE_0LG1LC_1RA0LF_0RB0LD_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LE_0RG1RC_1LA0RF_0LB0RD_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_10 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RF_1RA0LE_1LD0LD_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD1LF_1LA0RE_1RD0RD_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_11 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RF_1RA0LE_1LD0LD_0RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD1LF_1LA0RE_1RD0RD_0LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LG_1LE1LD_0RF1LA_0LC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RG_1RE1RD_0LF1RA_0RC1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RD_0RE1LA_1LA1RF_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LD_0LE1RA_1RA1LF_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_1LA0LE_0RG1RF_0LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_1RA0RE_0LG1LF_0RA0LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_15 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RB_1LE0LD_0RE0LF_1LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LB_1RE0RD_0LE0RF_1RA0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_16 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_17 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LD_1RE1LC_0RF1LA_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RD_1LE1RC_0LF1RA_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_18 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LD_1RE1LC_0RF1RA_1LG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RD_1LE1RC_0LF1LA_1RG0LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_19 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LC_1LE1LD_1RF0LA_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RC_1RE1RD_1LF0RA_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_20 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LC_1LE1LD_1RF1RG_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RC_1RE1RD_1LF1LG_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_21 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LC_0LF0LE_0RD0LD_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RC_0RF0RE_0LD0RD_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_22 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LC_0LF0LE_1RF0LD_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RC_0RF0RE_1LF0RD_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_23 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LD1LC_1RE0LA_0RF1LA_1RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_1RD1RC_1LE0RA_0LF1RA_1LB1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4898_24 : ~halts (TM_from_str "1RB0LD_0LC1LD_0RB1LC_0LE0RE_1RF0LF_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_0LB1RC_0RE0LE_1LF0RF_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
