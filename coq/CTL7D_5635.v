(* CTL7D_5635.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5635) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RB1LD_1LE0LG_0LF---_1RC0RC_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LB1RD_1RE0RG_0RF---_1LC0LC_0LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_01 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD1RF_1LA1LE_---0LC_0LE0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD1LF_1RA1RE_---0RC_0RE0LG_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_02 : ~halts (TM_from_str "1RB1LC_1RC1LA_1RD0RF_0RE---_1LF1LG_1LE0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RA_1LD0LF_0LE---_1RF1RG_1RE0LC_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_03 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD---_1LE0RG_1RE1LF_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1LD---_1RE0LG_1LE1RF_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD---_1LE1LG_1LF0RB_0LF1RA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD---_1RE1RG_1RF0LB_0RF1LA_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1LF0LC_0LD0RA_1RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_1RF0RC_0RD0LA_1LG0LF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_0RB0LC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RG0LA_1RE---_1RF0LB_0LB0RC_1RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RD_1LE1RB_1LF0LG_1LA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0LD0LD_1RE1LB_1RF0RG_1RA0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_08 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RF_0LG1LE_0RF0LA_1LD0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LF_0RG1RE_0LF0RA_1RD0LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1RA0LD_1RD1RE_---0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LF_1LA0RD_1LD1LE_---0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LE_0LA1LA_0RB0LF_---0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD1RE_0RA1RA_0LB0RF_---0RB_1LE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_11 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_0LG0LE_1LF1LE_0RC0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_0RG0RE_1RF1RE_0LC0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LG_0LD0LE_1LF1RA_0RE1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RG_0RD0RE_1RF1LA_0LE1RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF0LB_0LG0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RA0LB_0RF0RB_0RG0RD_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_14 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD0LA_1LE---_0RF1LC_0RB0LG_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD0RA_1RE---_0LF1RC_0LB0RG_0LG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_15 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD1RC_1LB1RE_1LF0LB_1RC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD1LC_1RB1LE_1RF0RB_1LC1RG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5635_16 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD---_0LA0RF_1LA0LF_0LD1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD---_0RA0LF_1RA0RF_0RD1LG_0LD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_17 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LB_1LA1RD_1LC1LF_0LG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RB_1RA1LD_1RC1RF_0RG0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_18 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RD_1LA1RD_1LC1LF_0LG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LD_1RA1LD_1RC1RF_0RG0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_19 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0LB_1LA1RD_1LC1LF_0LG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0RB_1RA1LD_1RC1RF_0RG0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_20 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RD_1LA1RD_1LC1LF_1LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LD_1RA1LD_1RC1RF_1RG0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RC_1LA1LD_1LF0LA_1RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LC_1RA1RD_1RF0RA_1LG0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LC_1LA1LF_1RB0LE_0RG1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RC_1RA1RF_1LB0RE_0LG1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RC_0RC0RF_1RG0RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5635_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LG_0LC0LF_1RD0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RG_0RC0RF_1LD0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
