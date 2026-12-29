(* CTL7D_6413.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6413) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_00 : ~halts (TM_from_str "1RB---_0LC1RA_0LB1RD_0RE0RD_0RF1LG_1LB1RE_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LA_0RB1LD_0LE0LD_0LF1RG_1RB1LE_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RD_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_02 : ~halts (TM_from_str "1RB---_0RC1LB_1LC0LD_1RE0LG_1RF0RB_1RA1RD_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1RC0RD_1LE0RG_1LF0LB_1LA1LD_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_03 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RB_0LD1LE_0LB0RC_0LG0LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LB_0RD1RE_0RB0LC_0RG0RA_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_04 : ~halts (TM_from_str "1RB---_1LC0LF_0LC1RD_0RE0RD_0RB0LG_1LA1RB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RC1LD_0LE0LD_0LB0RG_1RA1LB_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LA1LD_0RB0LE_1RF1LF_0LG0LB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RA1RD_0LB0RE_1LF1RF_0RG0RB_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RE0LE_0RB0LD_1RB0LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_0LE0RE_0LB0RD_1LB0RG_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RE0LD_0RC1LA_---1RF_1RA1RG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LE0RD_0LC1RA_---1LF_1LA1LG_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_08 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RF1LD_1LA0RE_1RD0LD_---1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LF1RD_1RA0LE_1LD0RD_---1LG_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_10 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RG_1LE1LF_---1LF_1LA1RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LG_1RE1RF_---1RF_1RA1LG_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_11 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_0LD1RA_1LE0RF_0RG0LB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA---_0RD1LA_1RE0LF_0LG0RB_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_12 : ~halts (TM_from_str "1RB0LE_0LC1LC_1LG1RD_1LA0RC_0LF---_0RF1RC_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RC_1RG1LD_1RA0LC_0RF---_0LF1LC_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_13 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LG1RD_1LA0RC_0LF---_0RF1RC_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RG1LD_1RA0LC_0RF---_0LF1LC_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_14 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RE0LD_0RB1LA_1RG0LF_0RF1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LE0RD_0LB1RA_1LG0RF_0LF1RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6413_15 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RG_0LB---_1LG1LF_1RA1RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LG_0RB---_1RG1RF_1LA1LC_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_16 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LG_0LD0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RG_0RD0LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_17 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD1LE_0LD1RB_1LF1LG_1LE1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD1RE_0RD1LB_1RF1RG_1RE1LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_18 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RA1LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LA1RG_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_19 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD---_0LD1RA_1LG0RA_1RE0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD---_0RD1LA_1RG0LA_1LE0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_20 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1LC_0LE0RG_1LF---_0LB0RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD1RC_0RE0LG_1RF---_0RB0LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LD1LA_1LA0RE_1LF1RE_1LG1LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RD1RA_1RA0LE_1RF1LE_1RG1RC_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_1LA0LG_0RB1LA_1LE0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RC_1RA0RG_0LB1RA_1RE0RE_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_23 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RB_0LE0LF_---1LB_1LA1RB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD0LB_0RE0RF_---1RB_1RA1LB_0RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6413_24 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LE_1LE---_1LG1LF_1LG0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0RE_1RE---_1RG1RF_1RG0RC_0RA1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
