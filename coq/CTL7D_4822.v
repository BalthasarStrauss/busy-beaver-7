(* CTL7D_4822.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4822) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_00 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RG_1RE0LD_1LG1RF_1RC---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LG_1LE0RD_1RG1LF_1LC---_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LG0LD_1RE1LD_0RF1LC_0RB0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1RG0RD_1LE1RD_0LF1RC_0LB0RD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_02 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RD0LB_0RA1RE_1RF---_0RG0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RC_1LD0RB_0LA1LE_1LF---_0LG0RD_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4822_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0LD_1RF1LG_1LB1RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0RD_1LF1RG_1RB1LE_0RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0RD_1LG0LD_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0LD_1RG0RD_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0RD_1LG0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0LD_1RG0RD_1LG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4822_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_1LB1RD_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_1RB1LD_1LB1RG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4822_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_1LB1RD_1RB1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_1RB1LD_1LB1RG_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4822_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LF_1LF1RD_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RF_1RF1LD_1LB1RG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4822_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LF_---1LD_1LG0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RF_---1RD_1RG0RE_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD1LD_1LE1LA_1RF0LG_---1LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD1RD_1RE1RA_1LF0RG_---1RE_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1LE0LF_0RA1RC_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1RE0RF_0LA1LC_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_13 : ~halts (TM_from_str "1RB1LA_1LC0RC_0LD1LA_1LE---_0LG1RF_1LD0RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0RD1RA_1RE---_0RG1LF_1RD0LF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE1LD_0LB1LE_0LG0RC_1RA0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1LE1RD_0RB1RE_0RG0LC_1LA0LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_15 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0RD_0LF1LE_0LB1RA_1RA---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1RD0LD_0RF1RE_0RB1LA_1LA---_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RC_1LA0LD_0RF0RC_0LB0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LC_1RA0RD_0LF0LC_0RB0LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_17 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD1RC_1RB1LE_1LF0LD_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD1LC_1LB1RE_1RF0RD_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_18 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LE_1LA1RF_1LC---_0RB1RC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0RE_1RA1LF_1RC---_0LB1LC_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_19 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LA1RE_---1LA_0RC1RF_1RE0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RA1LE_---1RA_0LC1LF_1LE0RG_0RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_20 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0LB_1RG0RE_0LF1RF_1RC---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD0RB_1LG0LE_0RF1LF_1LC---_1LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_21 : ~halts (TM_from_str "1RB1LB_1LC0LC_0LD1LD_0LE0LC_0RF1LG_1RE---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_0RD1RD_0RE0RC_0LF1RG_1LE---_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_22 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LF0RD_1RE1LD_---1RC_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LA_1RF0LD_1LE1RD_---1LC_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4822_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LC1LA_1RE0RB_1RB1RF_0LB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_0RC1RA_1LE0LB_1LB1LF_0RB0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4822_24 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
