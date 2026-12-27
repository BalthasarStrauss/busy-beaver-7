(* CTL7D_2399.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2399) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_00 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RA0LD_1RD1LE_0LG1RF_---0LA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LA0RD_1LD1RE_0RG1LF_---0RA_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE0LD_0LB1LA_0LF1LG_0RA---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE0RD_0RB1RA_0RF1RG_0LA---_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LG0LD_0LE0LA_1RF1RA_0RA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RG0RD_0RE0RA_1LF1LA_0LA0RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RF_1RE0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LF_1LE0RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RA0LD_1LE1LG_1RA0LC_1RE---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LA0RD_1RE1RG_1LA0RC_1LE---_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1RD_0RA1RE_1RF---_1RC0RD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1LD_0LA1LE_1LF---_1LC0LD_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LD_1LA1RE_1RG0RF_0LA1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RD_1RA1LE_1LG0LF_0RA1LD_---1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_07 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LG0LD_1LA0RF_---1LF_1RD1RC_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RG0RD_1RA0LF_---1RF_1LD1LC_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LC_1LE1RF_1LC0LE_0RB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD0RC_1RE1LF_1RC0RE_0LB---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_09 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RE_1RG0LA_0RF---_0LB1RD_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LE_1LG0RA_0LF---_0RB1LD_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_10 : ~halts (TM_from_str "1RB0LB_1RC0LE_0LD1RG_1RB1LD_1RF1LE_---0RA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_0RD1LG_1LB1RD_1LF1RE_---0LA_1LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_11 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LF_0LA0RE_0RC1LC_---0RA_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0RF_0RA0LE_0LC1RC_---0LA_0RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_12 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1LE1RG_1LF0LF_1RG0LE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD---_1RE1LG_1RF0RF_1LG0RE_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_13 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1LC_0LE0LA_1RF---_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1RC_0RE0RA_1LF---_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_14 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0LA_1RE0RC_1LF0LB_0LG1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0RA_1LE0LC_1RF0RB_0RG1RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_15 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_16 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD1LE_1LE1LA_0LF---_0RC1LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD1RE_1RE1RA_0RF---_0LC1RD_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_17 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF1LA_1RE0RE_1LC0RA_0LD1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF1RA_1LE0LE_1RC0LA_0RD1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2399_18 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LG1LD_0LE0RA_1RF---_0RB1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RG1RD_0RE0LA_1LF---_0LB1LG_1LF0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_19 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RC1RD_0LE1RC_1LA1LE_---0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LC1LD_0RE1LC_1RA1RE_---0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_20 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RG_0LE0LF_1LA1RC_0LG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LG_0RE0RF_1RA1LC_0RG---_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_21 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LA_0LA1LD_0RF0LA_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RA_0RA1RD_0LF0RA_1LD1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_22 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1RF_0LE0LD_1RE1LC_1LA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD1LF_0RE0RD_1LE1RC_1RA0LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_23 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD1RE_0LA0LD_0RA0RF_---0RG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RE_1RD1LE_0RA0RD_0LA0LF_---0LG_0RA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2399_24 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LD_1LA1LC_1RF0RA_0RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0RD_1RA1RC_1LF0LA_0LG1RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
