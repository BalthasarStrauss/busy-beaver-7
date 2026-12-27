(* CTL7D_4867.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4867) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_00 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LD1RA_1LE1LE_0LA1LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_0RD1LA_1RE1RE_0RA1RD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_01 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RG_1LE1RA_0LA0LF_1LD0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LG_1RE1LA_0RA0RF_1RD0RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_02 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LD_1LE1LD_1RA1LC_1RA0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RD_1RE1RD_1LA1RC_1LA0LC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4867_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0LD_1RE0RD_1LB0RG_1LG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0RD_1LE0LD_1RB0LG_1RG---_1LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4867_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RA0LD_1RE0RG_1LB0RG_1LG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LA0RD_1LE0LG_1RB0LG_1RG---_1LE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_05 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LD1LB_1LE1RG_1LF---_0RD1LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RD1RB_1RE1LG_1RF---_0LD1RA_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_06 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RA0LD_0LE1LD_1LB0RF_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LA0RD_0RE1RD_1RB0LF_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_07 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RA0RC_1LB1LB_1RG---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LD0RB_1LA0LC_1RB1RB_1LG---_1LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_08 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LE1LD_1LC1LG_0RF0LC_1LA1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RE1RD_1RC1RG_0LF0RC_1RA1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_---0LD_0LE1RE_1LF0LE_1RA0LG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_---0RD_0RE1LE_1RF0RE_1LA0RG_1RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LG0LD_0LE0LC_1RE0RA_0RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RG0RD_0RE0RC_1LE0LA_0LB0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1LB_0LE1RA_0LG0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC1RB_0RE1LA_0RG0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LC0LB_1LF0RA_1RG1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LE0RD_1RC0RB_1RF0LA_1LG1RE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RA0LF_1LD---_1RG0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_1LA0RF_1RD---_1LG0RC_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1RD_---0RF_0RG1RA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1LD_---0LF_0LG1LA_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_15 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_1LB1LG_---1RA_1RE0RB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_1RB1RG_---1LA_1LE0LB_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_16 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_1RE0RC_1RA1RD_1RG---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1LD0RB_1LE0LC_1LA1LD_1LG---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_17 : ~halts (TM_from_str "1RB0RF_1LC1LF_---0LD_1LE1LG_0RF0LB_1LD1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_---0RD_1RE1RG_0LF0RB_1RD1LA_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1RE1LC_1LD1RE_1RG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1LE1RC_1RD1LE_1LG0LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0RE0LC_---1LB_0RG1RC_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0LE0RC_---1RB_0LG1LC_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_20 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0RE0LC_---1LB_0RG1RC_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0LE0RC_---1RB_0LG1LC_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_21 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1LE1LD_1RA1RD_0RG0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1RE1RD_1LA1LD_0LG0RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_22 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1LA0LE_1LA1RC_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1RA0RE_1RA1LC_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA0LF_0RF---_1RG0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA0RF_0LF---_1LG0RC_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4867_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RC1LD_1LA0LC_0RC0LA_1RA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LC1RD_1RA0RC_0LC0RA_1LA1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
