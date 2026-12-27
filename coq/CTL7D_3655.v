(* CTL7D_3655.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3655) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_00 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RA0LB_0LE0LC_1RF0RC_1RE1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_0LA0RB_0RE0RC_1LF0LC_1LE1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1LA_1RE1LD_0RF0LC_---1RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1RA_1LE1RD_0LF0RC_---1LG_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_1RE0LC_0LF1LE_1RA0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_1LE0RC_0RF1RE_1LA0LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_03 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1RA_1RF1LE_0LD1LD_0RA1LC_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1LA_1LF1RE_0RD1RD_0LA1RC_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3655_04 : ~halts (TM_from_str "1RB0LD_1LC1LD_1LE0LD_1RA1LB_0RF1RF_1LG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1RE0RD_1LA1RB_0LF1LF_1RG1LE_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_05 : ~halts (TM_from_str "1RB0LD_1LC1RA_---1LA_1RE0RD_1RA0LF_1RD1LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_---1RA_1LE0LD_1LA0RF_1LD1RG_0RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_06 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD0LD_1RE0LB_1RF0RG_1RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LD0RD_1LE0RB_1LF0LG_1LA0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RD1RD_1LF0LE_---0RF_1RC1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LD1LD_1RF0RE_---0LF_1LC1LG_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RG_1RE0LA_1RF0LF_0LF1RB_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LG_1LE0RA_1LF0RF_0RF1LB_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_0RD0RG_1LE0RC_1LF---_1LB0LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_0LD0LG_1RE0LC_1RF---_1RB0RF_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_10 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD0RG_1LE0RB_1LF1LA_1LC1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_0LD0LG_1RE0LB_1RF1RA_1RC1RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_11 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RF_1RE0LA_1RB1RC_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LF_1LE0RA_1LB1LC_1LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_1RD1RG_1RE1LF_0LF0RA_0RA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1LD1LG_1LE1RF_0RF0LA_0LA1RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LE_1LA0LA_1RG1RF_0RE---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0RE_1RA0RA_1LG1LF_0LE---_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1RC0RG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1LC0LG_0RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1LG_0LF0LE_0LC0LF_1RA1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1RG_0RF0RE_0RC0RF_1LA1RA_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_1RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_1LG1LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RG_1LA1LE_1RB0LF_1RC0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LG_1RA1RE_1LB0RF_1LC0RF_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_1LB1LD_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_1RB1RD_0LA1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_1LG1LD_0RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_1RG1RD_0LG1RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1RE1LF_0LF---_1LA0LG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LB_1LE1RF_0RF---_1RA0RG_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_21 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RE_1LA0LD_1RF---_1RG0LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LE_1RA0RD_1LF---_1LG0RC_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3655_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD1LA_1LA1LD_0RF1RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD1RA_1RA1RD_0LF1LF_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RB_0LA0LE_1LA1RC_1RE1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LB_0RA0RE_1RA1LC_1LE1LG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3655_24 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LD0RB_0RA0LE_1LF1LA_---0LG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1RD0LB_0LA0RE_1RF1RA_---0RG_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
