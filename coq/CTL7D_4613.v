(* CTL7D_4613.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4613) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_1RF1RA_1LA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_1LF1LA_1RA0LG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RC1LD_1LB0LE_1RF0LD_0RF0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LC1RD_1RB0RE_1LF0RD_0LF0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA0RF_0RD1RA_1RG1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA0LF_0LD1LA_1LG1RB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1LG_0RB1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1RG_0LB1LF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4613_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE0LF_1RA1LG_1RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RB_0RE0RF_1LA1RG_1LA0RB_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_06 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RE1LD_1LA0RD_0RA0RC_1RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LE1RD_1RA0LD_0LA0LC_1LG0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1RD1RA_1LB0RE_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0RB0RD_1LD1LA_1RB0LE_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_08 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_0RE0LE_0RF0RB_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_0LE0RE_0LF0LB_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_09 : ~halts (TM_from_str "1RB0RF_1RC---_0LC1RD_1RE0LC_1RF0RG_1LD0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RC1LD_1LE0RC_1LF0LG_1RD0LE_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_10 : ~halts (TM_from_str "1RB0RF_1RC---_1LC1LD_1RG1RE_0LF0RA_0RC0LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC1RD_1LG1LE_0RF0LA_0LC0RE_1LC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_11 : ~halts (TM_from_str "1RB0RG_0RC1LE_0LD---_1LB1RF_0RD0LG_1RA0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_0RD---_1RB1LF_0LD0RG_1LA0RB_1LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LG0LD_0LE1LC_0RF1LG_1LB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RG0RD_0RE1RC_0LF1RG_1RB---_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1RD1RE_1RB0RA_1LB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RB0RD_1LD1LE_1LB0LA_1RB0LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_15 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_16 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RD_0RF0LE_0LC0LD_1LE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LD_0LF0RE_0RC0RD_1RE1LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_17 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RC_1LE1LE_0LD0LF_1RA1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LC_1RE1RE_0RD0RF_1LA1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_18 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD0LA_1RE1LE_1RF1RC_0LB---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD0RA_1LE1RE_1LF1LC_0RB---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_19 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LA1LF_1RE0LB_1LC1RE_1RG0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RA1RF_1LE0RB_1RC1LE_1LG0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_20 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RC_1LE0LA_1RA1LF_0LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LC_1RE0RA_1LA1RF_0RG0RD_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RG1LD_0RB0LA_1RF0LC_1RC0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LG1RD_0LB0RA_1LF0RC_1LC0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_22 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_1RE0LG_0RB1RE_---0LA_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RF_1LE0RG_0LB1LE_---0RA_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_23 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_1RE1LF_1RB1RB_1RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RA_1LE1RF_1LB1LB_1LB0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4613_24 : ~halts (TM_from_str "1RB1LD_0RC---_0LC1RD_0RE0RD_1LC1LF_1LG1LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_0RC1LD_0LE0LD_1RC1RF_1RG1RA_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
