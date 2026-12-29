(* CTL7D_6428.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6428) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_00 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_01 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD1LF_1LE---_0LE1RA_1LB0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD1RF_1RE---_0RE1LA_1RB0LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RB0LD_0LB0RA_1LA1RE_1LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LB0RD_0RB0LA_1RA1LE_1RG0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD0RE_1LC0LG_1LF1RC_1LB1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD0LE_1RC0RG_1RF1LC_1RB1RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_04 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RF0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LF0RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LE1LG_1RB1LB_1RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LE0RD_1RE1RG_1LB1RB_1LB0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_06 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_1RA0LE_1LA1LF_0LC---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LB_1LA0RE_1RA1RF_0RC---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_07 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RG_0LE---_1LE0LF_1RD1RB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD0LG_0RE---_1RE0RF_1LD1LB_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_0RE0LD_1LG1LF_0LB1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB1RD_0LE0RD_1RG1RF_0RB1RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LB1LD_1RE1RF_---1LA_0RG0RE_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RB1RD_1LE1LF_---1RA_0LG0LE_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_10 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0RG_0LE---_0RE1LF_1LE0LA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0LG_0RE---_0LE1RF_1RE0RA_0LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_11 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RE_0LD1RC_0RB0RE_1LF0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1LE_0RD1LC_0LB0LE_1RF0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_12 : ~halts (TM_from_str "1RB1RC_0LA1LE_0LC1RD_0RE0RD_1LC1LF_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RE_0RC1LD_0LE0LD_1RC1RF_1RA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_13 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1RE_1LD1LA_1LE0RF_---0RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1LE_1RD1RA_1RE0LF_---0LG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_0LE1LD_---0LC_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_0RE1RD_---0RC_0LE1LF_1RG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_15 : ~halts (TM_from_str "1RB1RD_0RC1LB_0RD1RG_1LE---_0LF0LA_0LA0LE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_0LD1LG_1RE---_0RF0RA_0RA0RE_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_16 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0LF1RE_1RG1LF_0RB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0RF1LE_1LG1RF_0LB0LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_17 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_0RD1LF_0RB0RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_0LD1RF_0LB0LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_18 : ~halts (TM_from_str "1RB1RF_0LC1LG_1LF1LD_1RE1RA_1LC0RE_1LB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RG_1RF1RD_1LE1LA_1RC0LE_1RB1LD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6428_19 : ~halts (TM_from_str "1RB1RF_0RC1LA_1RD---_1LE0RF_1LG0LB_0LE1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RA_1LD---_1RE0LF_1RG0RB_0RE1LA_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_1LE1LF_1RB1LB_0LB1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_1RE1RF_1LB1RB_0RB1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6428_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_1LE1LF_1RB1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_1RE1RF_1LB1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
