(* CTL7D_4658.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4658) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA1LF_0LA1LE_---0RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA1RF_0RA1RE_---0LG_0LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1LD_1RA1LF_0RB1LE_---0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC1RD_1LA1RF_0LB1RE_---0LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LA_0LE0LC_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RA_0RE0RC_1RG0LF_1RD0LE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_03 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD1RA_0LE---_1RF1LE_0LG0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD1LA_0RE---_1LF1RE_0RG0LA_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD0RG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD---_1LE0LE_1RF0LD_1RG0RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD---_1RE0RE_1LF0RD_1LG0LE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1LB_0LA1RE_1RD0LB_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1RB_0RA1LE_1LD0RB_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1LB_1LA1RE_1RD0LB_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1RB_1RA1LE_1LD0RB_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0RD_1RA0RB_1LA0LC_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0LD_1LA0LB_1RA0RC_1RG1RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RE_1LE1LG_0LA1LA_---0RB_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0LE_1RE1RG_0RA1RA_---0LB_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RA_1LE1RG_0LF1LE_0RC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LA_1RE1LG_0RF1RE_0LC1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_11 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_0LE---_1RA1LE_1RG1LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1LD1LA_0RE---_1LA1RE_1LG1RF_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_12 : ~halts (TM_from_str "1RB0LG_0RC1RA_0RD0LF_1RE0RB_1LC---_1LG0RF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0LD0RF_1LE0LB_1RC---_1RG0LF_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4658_13 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_1LE0RG_0LG0LF_1RF1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0RC_1RE0LG_0RG0RF_1LF1RA_1RC0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_14 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RE1LD_1LE---_0RE1RF_1LA0RE_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_1LE1RD_1RE---_0LE1LF_1RA0LE_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4658_15 : ~halts (TM_from_str "1RB0LG_1LC1LE_---0RD_1RF0LE_1LA0RF_1RE1RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_---0LD_1LF0RE_1RA0LF_1LE1LD_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_16 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---1LE_0RG1LF_1LE1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---1RE_0LG1RF_1RE1RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_17 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1LA0LE_---1LF_1RB1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1RA0RE_---1RF_1LB1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_18 : ~halts (TM_from_str "1RB0RA_0LC0RD_0LB1RD_1LE0RF_1RA0LD_0LB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LD_0RB1LD_1RE0LF_1LA0RD_0RB0LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA1LD_0LE0LG_0LF1LB_0LC1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA1RD_0RE0RG_0RF1RB_0RC1RD_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_20 : ~halts (TM_from_str "1RB0RB_1LC0RA_0RF0LD_1LE1LG_0LC0RC_1LB1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0LF0RD_1RE1RG_0RC0LC_1RB1RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RC1LD_0LE1LB_1LF0LA_1RG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LC1RD_0RE1RB_1RF0RA_1LG1LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_22 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LG_1LE0RD_0RA0LF_0LF1RC_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0RG_1RE0LD_0LA0RF_0RF1LC_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_23 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1LB0LE_1LG1LD_1LB0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1RB0RE_1RG1RD_1RB0LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4658_24 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE0RA_0LB---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LE0LA_0RB---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
