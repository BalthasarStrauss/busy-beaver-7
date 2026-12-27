(* CTL7D_5022.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5022) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1RG1RE_1LF---_1LA0LA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1LG1LE_1RF---_1RA0RA_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_1LF1LE_0LG0LD_1LA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_1RF1RE_0RG0RD_1RA0RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LA_1LE0LG_0LF1LE_1RA0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RA_1RE0RG_0RF1RE_1LA0RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RC_0LE1RG_1LF0RD_1LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LC_0RE1LG_1RF0LD_1RA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RC_0LE1RG_1RD1LF_1LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LC_0RE1LG_1LD1RF_1RA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RA_1LE1LD_0LA0LC_1LG1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LA_1RE1RD_0RA0RC_1RG1LC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_1LE1LD_1LA0LE_1LE0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_1RE1RD_1RA0RE_1RE0RG_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RB_1LE1RA_---0LA_0LD0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LB_1RE1LA_---0RA_0RD0RG_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RF_0LE---_1RA1LE_0RG1LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1LD0LF_0RE---_1LA1RE_0LG1RA_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_09 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RB_---1RE_0LA1LE_1LG1RG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_0RD0LB_---1LE_0RA1RE_1RG1LG_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LA_1RG1LE_---1LA_1RG0LC_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RA_1LG1RE_---1RA_1LG0RC_0LG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_11 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD---_1LE1RA_0LG1LD_0RC0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD---_1RE1LA_0RG1RD_0LC0RE_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1LC_1LG0RE_1LF1RB_1LA1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD1RC_1RG0LE_1RF1LB_1RA1RC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RG_1LE1RB_0LF1LF_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1LG_1RE1LB_0RF1RF_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1LC_---0RE_1LF1RB_1LA1LC_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1RC_---0LE_1RF1LB_1RA1RC_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_15 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LF1RD_1RE0LG_1RC---_1LA0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RF1LD_1LE0RG_1LC---_1RA0RF_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_16 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RE1LD_1LC0LA_1RA0RF_---1RE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1LE1RD_1RC0RA_1LA0LF_---1LE_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_17 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LE1LD_1LC---_1RF1LE_0RA0RF_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RE1RD_1RC---_1LF1RE_0LA0LF_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_18 : ~halts (TM_from_str "1RB0LG_0LC1LB_1LE0RD_1RC1RB_1RC0LF_1LA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1RE0LD_1LC1LB_1LC0RF_1RA1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_19 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RF1LD_0LE1LC_0RB0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LF1RD_0RE1RC_0LB0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_20 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RF1LD_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LF1RD_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5022_21 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF0LB_1LA0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF0RB_1RA0RF_1LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5022_22 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RB0RD_1RE---_1LF1RB_1LA0LF_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LB0LD_1LE---_1RF1LB_1RA0RF_1LE1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_23 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RB1LD_0RE0LE_---1RF_1LG1RF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LB1RD_0LE0RE_---1LF_1RG1LF_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5022_24 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RB1LD_0RE1LF_1LB1RE_---1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LB1RD_0LE1RF_1RB1LE_---1RA_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
