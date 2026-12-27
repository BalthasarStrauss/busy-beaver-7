(* CTL7D_3008.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3008) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1RD_---1LB_1RF1RC_1RG0RF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1LD_---1RB_1LF1LC_1LG0LF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3008_01 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LD0LC_1RA0LB_1RF1RG_1RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RD0RC_1LA0RB_1LF1LG_1LD1LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1RC_1RE0LE_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1LC_1LE0RE_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RD1LB_0RG1RA_1LC0LF_1RC---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LD1RB_0LG1LA_1RC0RF_1LC---_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_04 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LD_1RA0LC_1RA0RF_0LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RD_1LA0RC_1LA0LF_0RC0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RG1LD_1RA0LG_1RF0LF_1RC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LG1RD_1LA0RG_1LF0RF_1LC---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_0LF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_0RF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0LC1LB_0RG1RF_0LG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0RC1RB_0LG1LF_0RG---_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_09 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD0LB_1LE0LF_1RA0LD_0LG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0RD0RB_1RE0RF_1LA0RD_0RG1LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LF_1RA1RD_1LG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RF_1LA1LD_1RG0RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RF0LD_0LE0RD_0LC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LF0RD_0RE0LD_0RC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_12 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD0LC_0LE1LA_1RF1RA_1RG---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RD0RC_0RE1RA_1LF1LA_1LG---_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0LE1LG_1RF0LC_0RA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_0RE1RG_1LF0RC_0LA0LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD1LB_---1RA_1LF1RE_0LD0RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD1RB_---1LA_1RF1LE_0RD0LD_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_15 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RE0LC_0LF---_1RA1RB_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_0LE0RC_0RF---_1LA1LB_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_16 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RG_1LE0RA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LG_1RE0LA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_17 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LD1LG_1LE1LD_1RA0LF_1RE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0RD1RG_1RE1RD_1LA0RF_1LE0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_18 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0LE_1LE1RA_1RG1LC_---1LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0RE_1RE1LA_1LG1RC_---1RE_1LB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_19 : ~halts (TM_from_str "1RB0RE_1RC1LA_0RD---_1LD1LE_1RF0LB_1RA1RG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_0LD---_1RD1RE_1LF0RB_1LA1LG_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_20 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LC1LD_1RF1LE_1LD0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RC1RD_1LF1RE_1RD0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_21 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD---_1LE0LA_0RF0LG_0RA1LG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD---_1RE0RA_0LF0RG_0LA1RG_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_22 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RD1LC_1RE0LD_1RA1RG_1RC1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LD1RC_1LE0RD_1LA1LG_1LC1RA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_23 : ~halts (TM_from_str "1RB0RF_0LC1LA_1RD1LC_1RE0LD_1RA0RG_1RC1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_1LD1RC_1LE0RD_1LA0LG_1LC1RE_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3008_24 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1RC_1RA1LE_1LC0LD_0LA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1RD1LC_1LA1RE_1RC0RD_0RA0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
