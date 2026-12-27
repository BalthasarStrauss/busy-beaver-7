(* CTL7D_4962.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4962) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0RD_1LG1RC_0LF---_1LA1LD_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0LD_1RG1LC_0RF---_1RA1RD_1RF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE1RD_1LA1RE_1LF0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE1LD_1RA1LE_1RF0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE1LD_0LC1LF_0RB1RF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LE1RD_0RC1RF_0LB1LF_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RF1LD_1LA0LF_1RB1LE_1LG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LF1RD_1RA0RF_1LB1RE_1RG0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4962_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD0LC_1RE0LA_1LA1RD_---0RE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD0RC_1LE0RA_1RA1LD_---0LE_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_05 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RE0LD_0LB---_0RA0RF_1LE1RE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1LE0RD_0RB---_0LA0LF_1RE1LE_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_06 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_07 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE0RD_1LA1RC_0LA1RG_1LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE0LD_1RA1LC_0RA1LG_1RA1RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1RD_1LF1RE_1LA1RD_1LG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA1LD_1RF1LE_1RA1LD_1RG0LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_1LC0RD_0RA1RF_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_1RC0LD_0LA1LF_1RA1LG_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RB1LD_1LE1LG_1LA0LC_0LG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LB1RD_1RE1RG_1RA0RC_0RG1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD1LC_1RE1LF_0RA1RE_0LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RD1RC_1LE1RF_0LA1LE_0RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD1LC_1RE1RF_0RA1RE_0LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RD1RC_1LE1LF_0LA1LE_0RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RA0LD_0LE0LC_1RE0RA_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LA0RD_0RE0RC_1LE0LA_1RC1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_1RB1LE_1RA0LD_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_1LB1RE_1LA0RD_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_15 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_1RB1LE_1RA0LD_1RE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_1LB1RE_1LA0RD_1LE1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0LG_1LE1LD_0RF1LC_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0RG_1RE1RD_0LF1RC_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RA_1LA1LE_1LG1LC_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LA_1RA1RE_1RG1RC_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RA_1LB1LE_1LG1LC_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LA_1RB1RE_1RG1RC_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RA_1RD1LE_1LG1LC_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LA_1LD1RE_1RG1RC_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE1RG_1RE1LA_0LA1RD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE1LG_1LE1RA_0RA1LD_1LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RE_0LE1RG_1RD1LF_1LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LE_0RE1LG_1LD1RF_1RA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LE_0RC0LC_1LA1RD_1LG0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RE_0LC0RC_1RA1LD_1RG0LC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1RC1LE_0LG0LC_1LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1LC1RE_0RG0RC_1RA1RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4962_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_0LG0LE_0LG1LF_1LA0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_0RG0RE_0RG1RF_1RA0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
