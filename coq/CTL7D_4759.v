(* CTL7D_4759.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4759) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RD_1LC1RE_1LA1RB_0LG0RC_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LD_1RC1LE_1RA1LB_0RG0LC_0RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RD_1LC1RE_1LA1RB_0LG0RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LD_1RC1LE_1RA1LB_0RG0LC_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1LE0RD_1LF1LF_0LA0LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1RE0LD_1RF1RF_0RA0RE_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_0LF1LE_1RA0LD_0RA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_0RF1RE_1LA0RD_0LA1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD1RG_1RA0LE_1RA1LD_---1LB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RD1LG_1LA0RE_1LA1RD_---1RB_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE1RG_1LE1LA_0LA1RE_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE1LG_1RE1RA_0RA1LE_1LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_06 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0RA_1LE1LF_1LA0LE_1LE0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD0LA_1RE1RF_1RA0RE_1RE0RG_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4759_07 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD---_1RG0RE_1LA0LE_1RG0RF_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD---_1LG0LE_1RA0RE_1LG0LF_1RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_1RD1RG_1LE1RB_0LF1LF_0LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1LD1LG_1RE1LB_0RF1RF_0RA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_09 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE0LA_0RA1LE_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_1RD1RC_0RE0RA_0LA1RE_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4759_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC0LD_0RA1LE_0LA1LF_0LA---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC0RD_0LA1RE_0RA1RF_0RA---_0RA0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_11 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RD0LC_0RE---_1RF1RA_0LB0RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1LD0RC_0LE---_1LF1LA_0RB0LG_0RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0RC_1LE0RB_0LF0LC_1LA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD0LC_1RE0LB_0RF0RC_1RA0RB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4759_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE0LA_1LF1RD_1RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_1LE0RA_1RF1LD_1LB1RA_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_14 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RF1LD_0LE0LC_1RF0RB_1RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LF1RD_0RE0RC_1LF0LB_1LE1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_15 : ~halts (TM_from_str "1RB0LG_1RC---_0RD1LA_0RE1RD_1LF0RG_1LC0LC_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD1RA_0LE1LD_1RF0LG_1RC0RC_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_0RG1LE_1LD0LA_---1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_0LG1RE_1RD0RA_---1LG_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_17 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD---_1RE1LE_0LF0RB_1LG1RF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD---_1LE1RE_0RF0LB_1RG1LF_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_18 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1LE0LD_1LA0LE_1LF1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1RE0RD_1RA0RE_1RF1LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_19 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RF_0LA1LE_1LA1LD_---1RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LF_0RA1RE_1RA1RD_---1LG_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_20 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_---1LE_0LF0LF_0RA1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_---1RE_0RF0RF_0LA1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1LB0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1RB0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_22 : ~halts (TM_from_str "1RB0RA_0RC0LG_1LD0RA_1LE---_0LF0LD_0LG0LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RG_1RD0LA_1RE---_0RF0RD_0RG0RC_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4759_23 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RD1LB_1LG0LE_1LG1LF_1RA---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1LD1RB_1RG0RE_1RG1RF_1LA---_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4759_24 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1LF1RD_1LE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1RF1LD_1RE1LG_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
