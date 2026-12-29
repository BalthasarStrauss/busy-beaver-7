(* CTL7D_6357.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6357) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LF_0RE---_1LF0LA_0LG1LE_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RF_0LE---_1RF0RA_0RG1RE_1LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_01 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG0RA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG0LA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_02 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0LF_0LE---_0LD1RA_0RB1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0RF_0RE---_0RD1LA_0LB1RG_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_03 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0LE_0RA1LF_0RD---_0LG1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0RE_0LA1RF_0LD---_0RG1LA_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_04 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0LE_1RA0RD_1LF0LC_1LG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0RE_1LA0LD_1RF0RC_1RG---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_05 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LF0RA_1RE---_1LB1RA_0LG1RG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RF0LA_1LE---_1RB1LA_0RG1LG_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_06 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RE0LA_1RG0RF_0RB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LE0RA_1LG0LF_0LB0LF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_07 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LE1RE_1RG1LF_0RB0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RE1LE_1LG1RF_0LB0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_08 : ~halts (TM_from_str "1RB1RE_0LC---_0RC1RD_1LE1RF_0LC1LF_1LG0RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0LC1LD_1RE1LF_0RC1RF_1RG0LD_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD---_1LD1LA_1RF0RE_0RG1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD---_1RD1RA_1LF0LE_0LG1RF_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6357_10 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD0RC_1RE1LG_1RF1RC_0LD---_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_0LD0LC_1LE1RG_1LF1LC_0RD---_1RC1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RC_0RB1LF_1RC0RA_0LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1LC_0LB1RF_1LC0LA_0RG0RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_12 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_1RF1RA_---1LE_1RC0LE_1RB1LG_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_13 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD0RB_0LE0RC_1LG1LF_1RC---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD0LB_0RE0LC_1RG1RF_1LC---_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_0LE0LG_0RF1LD_0RB0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_0RE0RG_0LF1RD_0LB0RF_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE1LF_1RA1LB_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE1RF_1LA1RB_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_16 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RD0LC_1RE0RG_1LF1RD_1RA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0LD0RC_1LE0LG_1RF1LD_1LA1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_17 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LC1LA_0RF0LE_1LE1RF_0RC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RC1RA_0LF0RE_1RE1LF_0LC0LG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_18 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD1RB_1LE1LD_0RF0LE_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD1LB_1RE1RD_0LF0RE_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_19 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0RA_1LE0LD_0RC1LF_1RB0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD0LA_1RE0RD_0LC1RF_1LB0RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_20 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LE0LD_0RA1LG_---1LF_1RA0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RE0RD_0LA1RG_---1RF_1LA0LA_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_21 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LC0LD_---1LE_1LF0LE_0RG0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RC0RD_---1RE_1RF0RE_0LG0RD_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6357_22 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD0LE_0RG0LE_---1LF_1LD0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD0RE_0LG0RE_---1RF_1RD0RF_1LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
