(* CTL7D_2927.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2927) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA0RE_1LA0LA_1RB1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA0LE_1RA0RA_1LB1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD0LA_1RE1LG_1LC0LF_---1LB_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RB_1LD0RA_1LE1RG_1RC0RF_---1RB_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1LF_1LA0LG_1RD0LC_---1LE_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD1RF_1RA0RG_1LD0RC_---1RE_0LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_---1LA_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_---1RA_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LE1LG_1LA0LE_0RA1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RE1RG_1RA0RE_0LA1RC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_05 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1RF_1LA1LF_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1LF_1RA1RF_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LE1RD_1LD1RB_1LA---_0LB0LG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RE1LD_1RD1LB_1RA---_0RB0RG_0RB0LG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2927_07 : ~halts (TM_from_str "1RB0LF_0LC1LF_0RD1RD_1LE1RC_1LG0LF_1RA1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_0LD1LD_1RE1LC_1RG0RF_1LA1RB_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_08 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1LC_0RF0RA_1LC0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1RC_0LF0LA_1RC0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_09 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0LA_1RE1RB_1LC0LG_1LC0LE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0RA_1LE1LB_1RC0RG_1RC0RE_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_10 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE---_0LA1LE_0RG0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE---_0RA1RE_0LG0RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_11 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RF1LB_---1RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LF1RB_---1LG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_12 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RA_1LE---_1RG0LA_0LG1RB_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LA_1RE---_1LG0RA_0RG1LB_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RA_1LE1RC_1LA---_1LG1LE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LA_1RE1LC_1RA---_1RG1RE_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RD_1RE---_0LA0RA_1LA1LF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LD_1LE---_0RA0LA_1RA1RF_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_15 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LD_1RE1LA_1LD0LB_0RE0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RD_1LE1RA_1RD0RB_0LE0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_16 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LC1RD_0RE0RG_1LF---_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0RC1LD_0LE0LG_1RF---_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_17 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RE_1LE1LD_1RC0RF_0LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LE_1RE1RD_1LC0LF_0RG0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_18 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_0LE1LA_1RB1LE_1LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LF_0RE1RA_1LB1RE_1RG0RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LF_0LB1RG_1LC1RA_1LC0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RF_0RB1LG_1RC1LA_1RC0RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_20 : ~halts (TM_from_str "1RB0LF_1LB0RC_0RD1LA_1LD1RE_---1LC_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_0LD1RA_1RD1LE_---1RC_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_21 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD0LB_1RE0RD_1RF0RC_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD0RB_1LE0LD_1LF0LC_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_22 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LA0LB_0LC1RE_0RD1RD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1RA0RB_0RC1LE_0LD1LD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_23 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0RD_1RE1LD_0RB1LA_1RE0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD0LD_1LE1RD_0LB1RA_1LE0RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2927_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LE1RD_1RF0RC_0LA---_1RG0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RE1LD_1LF0LC_0RA---_1LG0RG_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
