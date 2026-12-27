(* CTL7D_5969.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5969) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5969_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LA_1LB1RA_0RG0LF_0LC0LE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0RA_1RB1LA_0LG0RF_0RC0RE_1LF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_01 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LC0RD_0RE1RD_1LF1LA_1RE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RC0LD_0LE1LD_1RF1RA_1LE0LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RF_0RD1LE_1RF0LB_1RA1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LF_0LD1RE_1LF0RB_1LA1LC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_1RF0LA_1LB0LG_0RC1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LC_1LF0RA_1RB0RG_0LC1LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_04 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD1RA_0LA0RC_---0LF_1LG1LF_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1LD1LA_0RA0LC_---0RF_1RG1RF_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_05 : ~halts (TM_from_str "1RB1LF_0RC0LD_0RD1LG_1RE0LB_1RF1RA_1LC1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_0LD1RG_1LE0RB_1LF1LA_1RC1LD_---1RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_06 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA---_1LD1RE_0LA1RA_0RG0LF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA---_1RD1LE_0RA1LA_0LG0RF_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_07 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD1RE_1RD0LC_1RF---_1LA0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD1LE_1LD0RC_1LF---_1RA0LG_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_08 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD1RD_0RA0RE_0LC1RE_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1RC_0RD1LD_0LA0LE_0RC1LE_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RC1LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_10 : ~halts (TM_from_str "1RB1LF_1LC1LG_1LD0RC_1RE0LA_1LB1RC_0LD0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_1RD0LC_1LE0RA_1RB1LC_0RD0RF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_11 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_0LE0LC_1RA0RG_---1RE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_0RE0RC_1LA0LG_---1LE_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LC_0RE0LA_0RB1RD_0LG---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD0RC_0LE0RA_0LB1LD_0RG---_0RE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_13 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LG_0LA1RE_0RB0RC_0LE0LC_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RG_0RA1LE_0LB0LC_0RE0RC_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_14 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RD_0RE0RG_1LE0RA_0LF1RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LD_0LE0LG_1RE0LA_0RF1LB_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_15 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_0RE1RA_1LF1LG_0LB0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_0LE1LA_1RF1RG_0RB0LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_16 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD---_0LD1RA_0RB0RF_1LG0RB_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RD---_0RD1LA_0LB0LF_1RG0LB_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_17 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD1RC_0LE0RB_0RB0LF_0LG---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD1LC_0RE0LB_0LB0RF_0RG---_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_18 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_0RD0LF_0LC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_0LD0RF_0RC0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_19 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RF0RD_1LE0LA_0LE0RA_0RC1RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_20 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LF1LD_1RE0LC_---1RB_0LG0LA_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RF1RD_1LE0RC_---1LB_0RG0RA_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_21 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1LE1LE_1LF0LC_1LA0RF_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_---0RD_1RE1RE_1RF0RC_1RA0LF_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_22 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LE0LD_1LC0LA_1LF---_1LA0RF_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RE0RD_1RC0RA_1RF---_1RA0LF_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_23 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LG1LD_1LE0LC_1LF1LC_0RA---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RG1RD_1RE0RC_1RF1RC_0LA---_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5969_24 : ~halts (TM_from_str "1RB1RA_0LC1RA_0RA1LD_1RC1LE_1LA0LF_0LG0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LA_0LA1RD_1LC1RE_1RA0RF_0RG0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
