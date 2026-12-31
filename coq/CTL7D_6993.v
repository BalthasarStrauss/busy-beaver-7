(* CTL7D_6993.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6993) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6993_00 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_1LD0LF_1LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_1RD0RF_1RG---_1LG0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1LC1RF_1LF0LE_1RC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1RC1LF_1RF0RE_1LC1LG_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_1LF1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_1RF1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6993_03 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA1LE_1LD0LF_1LG---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA1RE_1RD0RF_1RG---_1RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6993_04 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RC_1LA1LE_1LD0LF_1LG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LC_1RA1RE_1RD0RF_1RG---_1RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_05 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD1RB_1LE1RG_0LB1LF_---1LA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LD1LB_1RE1LG_0RB1RF_---1RA_0RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RE_1LA0LB_1LA0LE_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LE_1RA0RB_1RA0RE_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_07 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1LE1RF_0RE1RD_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1RE1LF_0LE1LD_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_08 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1RE_1LD1RF_1LG1LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1LE_1RD1LF_1RG1RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_09 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD1RG_0RE0LE_1LE1LF_1RB0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0LD1LG_0LE0RE_1RE1RF_1LB0LC_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6993_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1LC_1RE0LG_1LA0LE_0LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1RC_1LE0RG_1RA0RE_0RE1LG_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_11 : ~halts (TM_from_str "1RB0LF_1LC0LF_---1LD_1LE1LD_1RF1LG_0RA1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_---1RD_1RE1RD_1LF1RG_0LA1LF_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LF1LA_0RD1RE_0RB---_0LA1LG_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RF1RA_0LD1LE_0LB---_0RA1RG_1LG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_13 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD1RG_0LE1LD_---1LF_1LG0LA_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_1LD1LG_0RE1RD_---1RF_1RG0RA_0LC0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0RB_0LA1LC_0RG1RD_1LB1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0LB_0RA1RC_0LG1LD_1RB1RC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6993_15 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0RD_1LC0RC_1LF1LA_1RG0LA_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0LD_1RC0LC_1RF1RA_1LG0RA_1RD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_16 : ~halts (TM_from_str "1RB0LG_0LC0LD_---1RD_0RE1RF_1LE1LA_0RD1RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_---1LD_0LE1LF_1RE1RA_0LD1LD_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_17 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LA_0RE---_0RE1RF_0RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RA_0LE---_0LE1LF_0LG---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_18 : ~halts (TM_from_str "1RB0LG_1LC0LB_0RD0LB_0RG1RE_1RF0LB_0RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_0LD0RB_0LG1LE_1LF0RB_0LA0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_19 : ~halts (TM_from_str "1RB0LG_1LC0LD_---0LD_1RE1LA_0RE1RF_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_---0RD_1LE1RA_0LE1LF_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_20 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE1LA_0LC1LE_0RF1LA_0RB1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE1RA_0RC1RE_0LF1RA_0LB1LF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_21 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD0LB_1LE1LD_1RF0LC_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD0RB_1RE1RD_1LF0RC_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_22 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LD0RD_0RA1LE_1LF0LE_0LD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0RD0LD_0LA1RE_1RF0RE_0RD1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_23 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LF1LD_1LE0RA_0LB---_1RG0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RF1RD_1RE0LA_0RB---_1LG0LG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6993_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0RD_0RF1RC_0LF1LC_1RG0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0LD_0LF1LC_0RF1RC_1LG0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
