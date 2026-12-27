(* CTL7D_3740.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3740) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_1RE1LA_0RA0LB_1LD1LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_1LE1RA_0LA0RB_1RD1RE_1LA1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_01 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD1LB_0RE0RA_1RA1RD_1RD---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD1RB_0LE0LA_1LA1LD_1LD---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RA1LD_0RE1LG_1RA0LB_---1RD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LA1RD_0LE1RG_1LA0RB_---1LD_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_03 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LF_1RE0RC_1LA1RB_1LC0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RF_1LE0LC_1RA1LB_1RC0RG_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_04 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RD_1LE1RD_1LG1LA_0RB1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LD_1RE1LD_1RG1RA_0LB1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_05 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RC_1RE---_1LB1RB_0LG1LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1LC_1LE---_1RB1LB_0RG1RE_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_06 : ~halts (TM_from_str "1RB0LF_1RC0LB_0LD1RC_---1RE_1LF0RB_1LD1LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0RD1LC_---1LE_1RF0LB_1RD1RG_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RC_1LE0RE_0LF1RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD1LC_1RE0LE_0RF1LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_08 : ~halts (TM_from_str "1RB0LF_1RC0LC_1LD0RF_---1LE_1LB0LB_1RA1LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1RD0LF_---1RE_1RB0RB_1LA1RG_0RF1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0LG_1RE0RB_0LF---_1LA1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0RG_1LE0LB_0RF---_1RA1RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0LC_1LA1RE_1RD1RG_1RG0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0RC_1RA1LE_1LD1LG_1LG0RF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1RA_0RE---_1LE0LF_1RB0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1LA_0LE---_1RE0RF_1LB0RG_1LC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RA_1RG0LE_0LF1LE_1RD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1LA_1LG0RE_0RF1RE_1LD1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LB0RD_1LF0RE_1LF1RC_1LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RB0LD_1RF0LE_1RF1LC_1RA1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RG_1RE---_1LA1LG_1LE1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_0LD1LG_1LE---_1RA1RG_1RE1LG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_15 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0LA_---0RE_1RF0LB_0LG1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0RD0RA_---0LE_1LF0RB_0RG1RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_16 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_1LE0RA_0RB0LA_1LA1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1LD0LG_1RE0LA_0LB0RA_1RA1RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LC0RB_0LE1LA_0RC0RE_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RC0LB_0RE1RA_0LC0LE_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_18 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LA_1RB0LE_---1LA_1LC0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RA_1LB0RE_---1RA_1RC0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_19 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RA_1LE0RD_1LA1LC_1RC1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LA_1RE0LD_1RA1RC_1LC1RC_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_20 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_1LE---_1LG1RF_0RC1RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_1RE---_1RG1LF_0LC1LE_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_21 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RF1LD_1RE0LD_1RC1RD_1RG---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LF1RD_1LE0RD_1LC1LD_1LG---_0RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_22 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_0RA0RE_0LF0RE_1RD---_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_0LA0LE_0RF0LE_1LD---_1RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3740_23 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0LE0RG_1RF---_0RB1RE_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_0RE0LG_1LF---_0LB1LE_1RD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3740_24 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1RE1RA_1RF0RD_0LG0RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1LE1LA_1LF0LD_0RG0LA_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
