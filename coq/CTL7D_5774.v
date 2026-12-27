(* CTL7D_5774.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5774) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1LA---_1RB0RE_0LC1LC_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_1RA---_1LB0LE_0RC1RC_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_01 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LG1LD_0LE1LE_1RF1LC_0RB1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RG1RD_0RE1RE_1LF1RC_0LB1RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_0RE1RD_0LG0RB_---1LE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_0LE1LD_0RG0LB_---1RE_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB0LC_1RA0RE_1LA0RE_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB0RC_1LA0LE_1RA0LE_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0LA_1LA1RE_1RD---_1RG1LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0RA_1RA1LE_1LD---_1LG1RG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1LD1LE_1LB1LA_0RB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD1LG_1RD1RE_1RB1RA_0LB1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1LC_0LF1LE_---0RC_0RG1LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1RC_0RF1RE_---0LC_0LG1RF_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RB_0RC0LE_0LA0LD_1RB1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LB_0LC0RE_0RA0RD_1LB1RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RE1LD_1LE0LD_1RB0RA_1RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0LE1RD_1RE0RD_1LB0LA_1LD1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_09 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RD1LC_---1RB_0RF1RA_1LF0RG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1LD1RC_---1LB_0LF1LA_1RF0LG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_10 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RB_0LF0LC_1LG---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LB_0RF0RC_1RG---_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RD1LD_1LE0LG_0LF---_0RF1RB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LD1RD_1RE0RG_0RF---_0LF1LB_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD0LB_---1LE_1LF1RF_1RE1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD0RB_---1RE_1RF1LF_1LE1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1LC1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_1RC1LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_1LC0RB_0LC1LF_1RF0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1RA_1RC0LB_0RC1RF_1LF0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RB1LD_1LA1LF_1RA0LE_0RG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LB1RD_1RA1RF_1LA0RE_0LG0RC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_16 : ~halts (TM_from_str "1RB0LG_1LC1LF_0LC1RD_1RE1RC_0RB0RE_1LA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_0RC1LD_1LE1LC_0LB0LE_1RA1RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_17 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0LD_0RE0LF_0RB0RA_1LA1LD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_---0RD_0LE0RF_0LB0LA_1RA1RD_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_18 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_0RE1LE_0RB0LF_---1LA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LA0RD_0LE1RE_0LB0RF_---1RA_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_19 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0LD_0RA1LE_---0LF_1RA1LA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0RD_0LA1RE_---0RF_1LA1RA_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_20 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RF1RD_---0RE_1RF1RC_1LA1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LF1LD_---0LE_1LF1LC_1RA1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_21 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LD0LB_0RA0LE_0LB1LF_0RF0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0RD0RB_0LA0RE_0RB1RF_0LF0LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_22 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LE0LD_0LE---_0RB0LG_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RE0RD_0RE---_0LB0RG_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5774_23 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RE_---0LE_0RA1LF_0LE0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LE_---0RE_0LA1RF_0RE0RG_0RE1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5774_24 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RC_1RE0LF_1LF---_0RC1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1LD1LC_1LE0RF_1RF---_0LC1RA_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
