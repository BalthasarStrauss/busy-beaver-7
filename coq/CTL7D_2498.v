(* CTL7D_2498.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2498) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_00 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_0LE---_1LC0RF_1LG1RF_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_0RE---_1RC0LF_1RG1LF_1LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_01 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RA0LA_0RE0RF_---0RC_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LA0RA_0LE0LF_---0LC_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2498_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RB1LB_0RA0LE_---0LF_1LA1LD_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LB1RB_0LA0RE_---0RF_1RA1RD_1LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RA1LA_0LD0RE_1RF---_1RC1RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LA1RA_0RD0LE_1LF---_1LC1LB_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1RF0RC_0RC1LA_1RE1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1LF0LC_0LC1RA_1LE1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_05 : ~halts (TM_from_str "1RB0LG_1RC0LD_1RD0RB_1LE1RA_0LF0LE_1LB0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RD_1LD0LB_1RE1LA_0RF0RE_1RB0LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_06 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1LA_0LB0RF_---1LD_0RG1RF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RE_1LD1RA_0RB0LF_---1RD_0LG1LF_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_1LG1LE_---1LA_1RB0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LA_1RG1RE_---1RA_1LB0RF_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_08 : ~halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE0RF_0LA0LF_---1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1LD0LA_1RE0LF_0RA0RF_---1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_09 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE0LE_0RF---_1LF1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE0RE_0LF---_1RF1RC_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC1LD_0LE0RC_1RF1LE_1RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC1RD_0RE0LC_1LF1RE_1LA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_0RD1LF_1LE0RE_0LC---_1LG0LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_0LD1RF_1RE0LE_0RC---_1RG0RF_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD1LG_1LE---_1LD0LF_1RA1RC_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_0LD1RG_1RE---_1RD0RF_1LA1LC_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_13 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LB1LD_1LE1LC_0RE0RF_1LG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_1RB1RD_1RE1RC_0LE0LF_1RG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RE0LD_0RE1LE_1LF---_0LG0LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_0LE0RD_0LE1RE_1RF---_0RG0RF_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2498_15 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RC1LA_1LG0LE_0LF0LA_0LC1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_1LC1RA_1RG0RE_0RF0RA_0RC1RD_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1RD_1RE1LD_1LB0LF_---1LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA1LD_1LE1RD_1RB0RF_---1RG_1RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_17 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RC_0LG0LE_1LF0LE_0LC---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LC_0RG0RE_1RF0RE_0RC---_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LC0LC_0RF0RC_1LA---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RC0RC_0LF0LC_1RA---_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_19 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD1LA_0LE0RD_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD1RA_0RE0LD_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_20 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RF_1LF0LE_0RD0LD_1RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LF_1RF0RE_0LD0RD_1LA0RD_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_21 : ~halts (TM_from_str "1RB0RB_0LC0LB_1LD1LC_0RE0LB_1RF1RE_1RG1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_1RD1RC_0LE0RB_1LF1LE_1LG1LC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_22 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RD0RD_1LE0LE_1LF1LD_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_1LD0LD_1RE0RE_1RF1RD_1LG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_23 : ~halts (TM_from_str "1RB0RB_0LC1LD_1LE1LD_1LC0RA_1RF1LB_---0RG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RD_1RE1RD_1RC0LA_1LF1RB_---0LG_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2498_24 : ~halts (TM_from_str "1RB0RB_0LC1RC_0RE1RD_1LA0RB_1LF---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_0LE1LD_1RA0LB_1RF---_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
