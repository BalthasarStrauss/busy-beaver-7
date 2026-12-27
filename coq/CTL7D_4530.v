(* CTL7D_4530.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4530) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_00 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA0RA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA0LA_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_01 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RF_1LE---_0LE0LA_0RF1RB_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LF_1RE---_0RE0RA_0LF1LB_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_02 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD1RD_1RE0RB_0LA0LF_0RG0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD1LD_1LE0LB_0RA0RF_0LG0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_03 : ~halts (TM_from_str "1RB1LB_0RC1RE_1LD0LG_0LE---_0RA0LF_1LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LE_1RD0RG_0RE---_0LA0RF_1RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_04 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LD0RD_1RB0LE_1RF1LG_1RC---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RD0LD_1LB0RE_1LF1RG_1LC---_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_05 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LE0RD_1RF1LE_1RF0LG_---1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LA_1RE0LD_1LF1RE_1LF0RG_---1LC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_06 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_07 : ~halts (TM_from_str "1RB1LC_1LB1LA_0RD0LE_1LG1RE_0RF0RE_1LD0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RA_0LD0RE_1RG1LE_0LF0LE_1RD0RB_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4530_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RD0RE_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LB_0RA1LG_0LD0LE_0RE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_09 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1LF_1LA0RG_1RA0LE_---0LE_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD1RF_1RA0LG_1LA0RE_---0RE_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_10 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_0RG0LA_0LF1LE_1RB1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_0LG0RA_0RF1RE_1LB1RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_11 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RG0LE_1RB1LF_0LA1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LG0RE_1LB1RF_0RA1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RF_1RG0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LF_1LG0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_13 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RA_0LF0LE_0RB1LB_1LB0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0LA_0RF0RE_0LB1RB_1RB0RD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4530_14 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LD_0LE1LD_1RA0LC_0RA0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1RD_0RE1RD_1LA0RC_0LA0LE_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_15 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RA1LD_1LE1RG_1LB0LG_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RF_1LA1RD_1RE1LG_1RB0RG_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4530_16 : ~halts (TM_from_str "1RB1RF_1LC1RC_---1LD_1LE0LA_0RF0LD_1LC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_---1RD_1RE0RA_0LF0RD_1RC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
