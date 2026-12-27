(* CTL7D_5091.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5091) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_00 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD0RA_0LE0LD_1LF0RF_1LG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1RD0LA_0RE0RD_1RF0LF_1RG1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_01 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LE1RD_1RB0RC_1LF1LG_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1RE1LD_1LB0LC_1RF1RG_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5091_02 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RA0LD_1LE0LF_0RA---_1LG0RC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LA0RD_1RE0RF_0LA---_1RG0LC_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_03 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RE0RD_0RG1LB_---1RD_1RG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LE0LD_0LG1RB_---1LD_1LG1RD_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LD_0LF0LG_1LA---_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RD_0RF0RG_1RA---_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_05 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LE0LD_1LC1LB_1RF0LC_---0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RE0RD_1RC1RB_1LF0RC_---0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_06 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RF0LD_1LE1LG_1LC0LE_0RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1LF0RD_1RE1RG_1RC0RE_0LB1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_07 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RF0LD_1LE1LC_0LC0LB_0RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1LF0RD_1RE1RC_0RC0RB_0LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_08 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF0LD_1LE1LG_1LC0LE_0RB1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LF0RD_1RE1RG_1RC0RE_0LB1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_09 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RF1LD_1LA0LF_1RB1LE_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LF1RD_1RA0RF_1LB1RE_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_0LE1LC_1RE1LC_1RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_0RE1RC_1LE1RC_1LA0LG_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_11 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LE1RD_1RB0RC_0LE1LF_0LA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RE1LD_1LB0LC_0RE1RF_0RA0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_12 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE0LG_1RC---_0RC0RE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0RD_0RE0RG_1LC---_0LC0LE_1RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_0LE1LC_1LF0LD_1RB---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0RB_0RE1RC_1RF0RD_1LB---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_14 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RF0RB_1LE0RB_1LC0LB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0LF0LB_1RE0LB_1RC0RB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_15 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RD0LC_0RE0RB_0LF1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LD0RC_0LE0LB_0RF1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_16 : ~halts (TM_from_str "1RB1RC_1LC1RC_1LE1RD_0RE0RB_---0LF_1RG0LA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1RE1LD_0LE0LB_---0RF_1LG0RA_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_17 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RA1LD_1LA0LC_0LF0RD_---1LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0LA1RD_1RA0RC_0RF0LD_---1RG_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_18 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD1LB_1LE1LG_1LA1LF_1LE0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD1RB_1RE1RG_1RA1RF_1RE0LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_19 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RE_1LG1LC_0RG0LF_0LD0RF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LE_1RG1RC_0LG0RF_0RD0LF_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_20 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE0RG_1LB1LF_0LB0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE0LG_1RB1RF_0RB0RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_21 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD---_1LE0LE_1RF0LD_1RG0RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD---_1RE0RE_1LF0RD_1LG0LE_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_22 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RA_1LE0LE_1RF0LD_1LC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD1LA_1RE0RE_1LF0RD_1RC0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_23 : ~halts (TM_from_str "1RB1RC_1RC0RE_1LD0LF_---1LE_1RG0LA_1RG0LD_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1RD0RF_---1RE_1LG0RA_1LG0RD_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5091_24 : ~halts (TM_from_str "1RB1RC_1RC0RE_1RD0RA_0LE0LD_1RF1LE_0RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LE_1LD0LA_0RE0RD_1LF1RE_0LG0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
