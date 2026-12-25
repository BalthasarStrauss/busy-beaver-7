(* CTL7D_940.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 940) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_00 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_0RE1RB_---1RF_1LC1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_0LE1LB_---1LF_1RC1LG_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_01 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_0RE1RB_---1RF_1RG0LC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_0LE1LB_---1LF_1LG0RC_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_02 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LA1LB_1RE0LG_---1RF_1RG0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RA1RB_1LE0RG_---1LF_1LG0RC_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_03 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LF1RD_1RE1LA_1RC---_1LG0LF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RF1LD_1LE1RA_1LC---_1RG0RF_1RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LD_0LB1LA_1RE1RF_0RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1LE1RD_0RB1RA_1LE1LF_0LG0LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_05 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LA0RD_1LA0LC_1RF0RD_1LA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RA0LD_1RA0RC_1LF0LD_1RA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_06 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF1LD_1LA0LA_1LA1RE_---0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF1RD_1RA0RA_1RA1LE_---0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_07 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF1LD_1LA0LA_1LA1RE_---0LG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF1RD_1RA0RA_1RA1LE_---0RG_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_08 : ~halts (TM_from_str "1RB1LC_0LC0RE_1LF1LD_1LA0LA_1LA1RE_---1RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_1RF1RD_1RA0RA_1RA1LE_---1LG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_09 : ~halts (TM_from_str "1RB1LC_0LC0RF_---0LD_0LE1LF_1LF0RG_1RG1LA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_---0RD_0RE1RF_1RF0LG_1LG1RA_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_10 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LF1LD_1RE0RE_0RA0LA_0RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RF1RD_1LE0LE_0LA0RA_0LG0RC_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_11 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LG1RD_1LE---_1RF1LD_0RA0LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RG1LD_1RE---_1LF1RD_0LA0RG_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_12 : ~halts (TM_from_str "1RB1LC_0LC0RG_0RE1LD_0LB0LC_1RF0RF_1RA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_0LE1RD_0RB0RC_1LF0LF_1LA0LD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_13 : ~halts (TM_from_str "1RB1LC_0LC0RG_1LE1LD_0LE0LA_0RF0LE_0LG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_1RE1RD_0RE0RA_0LF0RE_0RG---_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_14 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RF1LD_1LE0LF_0RA0LD_1LD0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_1LF1RD_1RE0RF_0LA0RD_1RD0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_15 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RF1LD_1LE0LF_0RA0LD_1RB0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_1LF1RD_1RE0RF_0LA0RD_1LB0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_16 : ~halts (TM_from_str "1RB1LC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_17 : ~halts (TM_from_str "1RB1LC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_18 : ~halts (TM_from_str "1RB1LC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_19 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RD0LB_1RE---_0RF0RC_1LA0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LD0RB_1LE---_0LF0LC_1RA0LG_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_940_20 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RD1LB_1RE0RF_1LA0RD_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LD1RB_1LE0LF_1RA0LD_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_940_21 : ~halts (TM_from_str "1RB1LC_0LC1LD_0RF0RD_1LE1RC_1LB0LD_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RD_0LF0LD_1RE1LC_1RB0RD_1LG0LD_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_22 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LA1LB_0RA1LE_0RF1RG_---1RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RD_1RA1RB_0LA1RE_0LF1LG_---1LE_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_940_23 : ~halts (TM_from_str "1RB1LC_0LC1LD_1RE0LD_1LB0RA_0RF1RC_1RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RD_1LE0RD_1RB0LA_0LF1LC_1LA0LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_940_24 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LA0LD_1LA1LA_0RG1RF_---1RE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RE_1RA0RD_1RA1RA_0LG1LF_---1LE_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
