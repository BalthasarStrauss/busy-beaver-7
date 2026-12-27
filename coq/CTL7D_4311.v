(* CTL7D_4311.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4311) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4311_00 : ~halts (TM_from_str "1RB1LF_0RC0LC_1RD0RC_1RE1RG_1LE0LA_0LE1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1LD0LC_1LE1LG_1RE0RA_0RE1LB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD---_1LE1RG_0LF0LB_1RF0RD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD---_1RE1LG_0RF0RB_1LF0LD_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_02 : ~halts (TM_from_str "1RB1LF_0RC1LG_1RD0LA_1RE0LF_1RF1RG_0LA1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_1LD0RA_1LE0RF_1LF1LG_0RA1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_03 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LD_0LE1RG_0LF1LE_1RC0LF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LD0RD_0RE1LG_0RF1RE_1LC0RF_0LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_04 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RD1LA_1RG0RE_1LC0RA_0LC1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LD1RA_1LG0LE_1RC0LA_0RC1RE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4311_05 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LA1RD_---0RG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RA1LD_---0LG_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4311_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0LA_1LA1RD_---1RB_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0RA_1RA1LD_---1LB_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1RE0RG_0RC1RC_---0LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1LE0LG_0LC1LC_---0RA_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA1LD_1LE1LA_1LA0RA_0LG1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA1RD_1RE1RA_1RA0LA_0RG1RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_09 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0RG_1RE0RA_1LA1LE_1RD0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0LG_1LE0LA_1RA1RE_1LD0RE_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_10 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD0RF_1LE1RB_0LE1LF_1LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1RD0LF_1RE1LB_0RE1RF_1RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RF_1LA1LD_1LF0LD_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LF_1RA1RD_1RF0RD_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_12 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RE_0LA1LD_1LE0RD_1LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0LE_0RA1RD_1RE0LD_1RD0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RA_1LE0LD_1LF---_1LG0LA_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LA_1RE0RD_1RF---_1RG0RA_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RF_1RE---_0LA0LF_1LA0RE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LF_1LE---_0RA0RF_1RA0LE_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_15 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RF_1LE0LG_---0LA_1LA0RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0LF_1RE0RG_---0RA_1RA0LD_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_16 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RF_1LA1LD_0RA1LC_1RG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LF_1RA1RD_0LA1RC_1LG0RD_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_17 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RF_1LA1LD_0RA1LC_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LF_1RA1RD_0LA1RC_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_18 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RF_1LA1LD_1LG1LC_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LF_1RA1RD_1RG1RC_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4311_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1LF_---0LE_0LA1LE_1LD0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1RF_---0RE_0RA1RE_1RD0LG_1RE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_20 : ~halts (TM_from_str "1RB1LG_0LC0RA_0RE1LD_1LE---_0LF0LE_1RF0LB_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_0LE1RD_1RE---_0RF0RE_1LF0RB_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_21 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RF1LD_1LE---_0LF0LE_1RF0LB_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_1LF1RD_1RE---_0RF0RE_1LF0RB_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_22 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RA_1LE1RC_1RF0LE_1LC0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LA_1RE1LC_1LF0RE_1RC0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_23 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1RC_1RE---_0RF1RF_1RC0RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1LC_1LE---_0LF1LF_1LC0LB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4311_24 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0LD_1LE0LA_1RF1RE_1LD0RE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0RD_1RE0RA_1LF1LE_1RD0LE_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
