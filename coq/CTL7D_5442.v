(* CTL7D_5442.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5442) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_00 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LF0LF_0RG1LB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RF0RF_0LG1RB_1LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_01 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LF0LG_1RF1LA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RF0RG_1LF1RA_0LF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_02 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LA0LF_0RG1LB_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RA0RF_0LG1RB_1LG1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_03 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1RD_0LE0RB_0LF1LG_1RF1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1LD_0RE0LB_0RF1RG_1LF1LD_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_04 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RD0LC_1LE---_1RA0LF_1LA0LG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LD0RC_1RE---_1LA0RF_1RA0RG_0LE1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_05 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RG1LD_0LE1LD_1LA0LF_0RC1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LG1RD_0RE1RD_1RA0RF_0LC1RB_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_06 : ~halts (TM_from_str "1RB1RB_1LC1RC_1RE0LD_1LC1RG_---1LF_1LG1RF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LC_1LE0RD_1RC1LG_---1RF_1RG1LF_0LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_07 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RE_0RF1LE_0LD0LC_0RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LE_0LF1RE_0RD0RC_0LA1LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_08 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD1RF_1RB0LE_0RF0LG_1LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_1RD1LF_1LB0RE_0LF0RG_1RC0LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_09 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD1LC_1RE1LA_1RA0RF_---1RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD1RC_1LE1RA_1LA0LF_---1LG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_10 : ~halts (TM_from_str "1RB1RC_0LC0LC_---1LD_0RE0LG_1LB1RF_1RE0RA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RC_---1RD_0LE0RG_1RB1LF_1LE0LA_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_11 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD0LA_1LE1LB_1RC0RF_---1RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1RD0RA_1RE1RB_1LC0LF_---1LG_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_12 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LE1RD_0RC0RB_---0LF_1RG1LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RE1LD_0LC0LB_---0RF_1LG1RF_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_13 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LE1RD_0RC0RB_---0LF_1RG1LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RE1LD_0LC0LB_---0RF_1LG1RF_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_14 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0LD_1RE1LF_1LF1RF_0RA0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD0RD_1LE1RF_1RF1LF_0LA0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_15 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_1LE0LD_0LA0RE_0RE0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LF_1RE0RD_0RA0LE_0LE0LG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_16 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RD_1RG0LE_0LF0LB_1RA0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LD_1LG0RE_0RF0RB_1LA0LF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_17 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RD_1RG0LE_0LF0LB_1RA1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LD_1LG0RE_0RF0RB_1LA1RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_18 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD0RB_---1RE_0LF1LE_1LA0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD0LB_---1LE_0RF1RE_1RA0RG_0LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_19 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0LE_1LE1RG_0LF1RF_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0RE_1RE1LG_0RF1LF_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_20 : ~halts (TM_from_str "1RB1RC_1RC1RF_0LD0RA_0LE1LD_1RB1LF_1LE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_0RD0LA_0RE1RD_1LB1RF_1RE0LG_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5442_21 : ~halts (TM_from_str "1RB1RC_1RC1RG_0LD0RA_---1LE_0LF1LE_1RB1LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_0RD0LA_---1RE_0RF1RE_1LB1RG_1RF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_22 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RE0RD_1RC0LB_0LF---_1LG1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_0LE0LD_1LC0RB_0RF---_1RG1RF_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_23 : ~halts (TM_from_str "1RB1RD_0LC1RG_1LE0RD_1RC0LB_0RA0LF_0RB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_1RE0LD_1LC0RB_0LA0RF_0LB1RC_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5442_24 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD0LF_1LE1RA_1RB1LC_1LF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RD0RF_1RE1LA_1LB1RC_1RF1RG_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
