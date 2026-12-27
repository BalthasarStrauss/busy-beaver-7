(* CTL7D_4527.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4527) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_00 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RD_1RA0LE_1RB1LF_0LG1LE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LD_1LA0RE_1LB1RF_0RG1RE_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1LE_1LA0RB_1LG0LF_1RB---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1RE_1RA0LB_1RG0RF_1LB---_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_02 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RD0LB_0LC0RE_1RF1RG_1RD1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LD0RB_0RC0LE_1LF1LG_1LD1LE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RB_0LE0LA_---0LF_0RF0LG_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LB_0RE0RA_---0RF_0LF0RG_1RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LC0LD_0RE0RF_1LG0LC_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RC0RD_0LE0LF_1RG0RC_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4527_05 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RE_1LE0RG_1LF0LE_0LG1RA_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0LE_1RE0LG_1RF0RE_0RG1LA_0LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_06 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RD_1RG0LA_0LF1LA_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LD_1LG0RA_0RF1RA_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_07 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_1RG0LA_0LF1LE_1RF1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_1LG0RA_0RF1RE_1LF1RB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_08 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RD_1RG0LA_0LF1LA_1LA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LD_1LG0RA_0RF1RA_1RA1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RE1LD_1LC---_0RA0LF_1LG0LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1LE1RD_1RC---_0LA0RF_1RG0RC_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_11 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RD_0RE0LG_---1RF_1LA1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LD_0LE0RG_---1LF_1RA1LG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_12 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RF_1RB0LE_0LA1LE_1RG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LF_1LB0RE_0RA1RE_1LG1RD_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_13 : ~halts (TM_from_str "1RB1RA_0LC0LF_0RA1LD_0LE0RB_0RA1LG_1RE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_0LA1RD_0RE0LB_0LA1RG_1LE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_14 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LG1LD_1LE0LC_1RA1RF_1LB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RG1RD_1RE0RC_1LA1LF_1RB0LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_15 : ~halts (TM_from_str "1RB1RC_0LA1RD_1LD0RG_---1LE_1LF0LA_0RC0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LD_1RD0LG_---1RE_1RF0RA_0LC0RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_16 : ~halts (TM_from_str "1RB1RC_1RC1RF_1LD1RA_1LB1LE_1LF0LD_1RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1RD1LA_1RB1RE_1RF0RD_1LG0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_17 : ~halts (TM_from_str "1RB1RD_0LC0RE_1RA1LC_0RC1RE_0LF0LG_---1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_1LA1RC_0LC1LE_0RF0RG_---1LC_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_18 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RB0LD_1LC0LE_1RA1RF_0RG---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1LB0RD_1RC0RE_1LA1LF_0LG---_1LD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA1LD_1LE1LC_0RB0LD_1RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA1RD_1RE1RC_0LB0RD_1LG1LB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4527_20 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LF_1LE0LD_1LB0LD_0RF1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RF_1RE0RD_1RB0RD_0LF1LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
