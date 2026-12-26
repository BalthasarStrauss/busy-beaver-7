(* CTL7D_1759.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1759) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_00 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RD0LB_1RG1LE_1RF---_---0RC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LD0RB_1LG1RE_1LF---_---0LC_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF0LD_1LA1LG_1LC1RB_0LA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF0RD_1RA1RG_1RC1LB_0RA0RB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LC1LD_0RF0LF_1LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RC1RD_0LF0RF_1RA1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_0RE0LG_1RA0LF_1LE1LD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_0LE0RG_1LA0RF_1RE1RD_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_---0LD_1LE0LF_1RA0LB_1LD1LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_---0RD_1RE0RF_1LA0RB_1RD1RG_1LF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD0LC_1LE1LC_1RF0LE_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD0RC_1RE1RC_1LF0RE_1LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD1LB_0RB0RA_1LG1LF_1LA---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD1RB_0LB0LA_1RG1RF_1RA---_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_07 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LB_0RE---_1RA1RG_1RB1LB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RB_0LE---_1LA1LG_1LB1RB_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_08 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_1LE1RA_0RF1RD_---1RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_1RE1LA_0LF1LD_---1LD_0RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LF0RF_1LG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RF0LF_1RG0LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RA---_1LF1LG_1RF0RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RA0RC_0LA---_1RF1RG_1LF0LG_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_1LC1LE_1LD1RA_1RE1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_1RC1RE_1RD1LA_1LE1LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD1LB_---1RA_0LF1RE_0LD0RB_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD1RB_---1LA_0RF1LE_0RD0LB_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD1LB_---1RA_1LF1RE_1LD0RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD1RB_---1LA_1RF1LE_1RD0LD_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_14 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LB_1LE0RA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RB_1RE0LA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_15 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LE_1RE0RB_1RF0LA_1LG1LA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RE_1LE0LB_1LF0RA_1RG1RA_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_16 : ~halts (TM_from_str "1RB0RE_1RC0RG_0RD0RC_1LE0LB_0LF0LD_1LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0LD0LC_1RE0RB_0RF0RD_1RA0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_17 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RE_---0RE_1RA0LF_1LE0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0LE_---0LE_1LA0RF_1RE0RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1759_18 : ~halts (TM_from_str "1RB0RE_1RC1LC_1RD1LC_0LC1RA_1RF1LD_---0RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1LD1RC_0RC1LA_1LF1RD_---0LG_0LC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_19 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RF0LC_1RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LF0RC_1LB0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_20 : ~halts (TM_from_str "1RB0RF_0LC0RC_1RE1LD_1LC1LB_1RA0LE_---0RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_1LE1RD_1RC1RB_1LA0RE_---0LG_1LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_21 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_0RE1RA_1LF1RE_0LG0LA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_0LE1LA_1RF1LE_0RG0RA_0RA1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_22 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_0RE0LE_0RF0LG_1LG1RA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD---_0LE0RE_0LF0RG_1RG1LA_1RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_23 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD1LA_1RE1LG_1LC0LA_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD1RA_1LE1RG_1RC0RA_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1759_24 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0RD_0LE1LE_1RA1LD_---0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0LD_0RE1RE_1LA1RD_---0LG_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
