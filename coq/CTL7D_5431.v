(* CTL7D_5431.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5431) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_00 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1RE_1LE0LE_1RF0LD_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LC_1LD1LE_1RE0RE_1LF0RD_0LA1LG_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_01 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LE1RD_0RC0RB_---0LF_1RG1LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RE1LD_0LC0LB_---0RF_1LG1RF_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_02 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RD_0LF0LD_0RA1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LD_0RF0RD_0LA1RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_03 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1LE1RG_0LF1RF_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1RE1LG_0RF1LF_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_04 : ~halts (TM_from_str "1RB1RD_0LC0RF_0RA0LD_1RE1LB_0LF0RD_1RG1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0LA0RD_1LE1RB_0RF0LD_1LG1RC_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_05 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD1LG_0LE0RF_0RA1LC_0LA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_1RD1RG_0RE0LF_0LA1RC_0RA0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_06 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RC_1LG0RE_0LA0RF_0LF1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD1LC_1RG0LE_0RA0LF_0RF1LE_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_07 : ~halts (TM_from_str "1RB1RD_1LC---_1LD1RC_1LG0RE_1LG0RF_0LF1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RD1LC_1RG0LE_1RG0LF_0RF1LE_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RA0LB_1RE1LB_---0RF_1LB0LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LA0RB_1LE1RB_---0LF_1RB0RA_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_09 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RA0LB_1RE1LB_---0RF_1LB0RF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LA0RB_1LE1RB_---0LF_1RB0LF_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_10 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RA0LB_1RE1LB_---1RF_1LF1LC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LA0RB_1LE1RB_---1LF_1RF1RC_0RD0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1LE_1RA1RE_1LA0LC_1LB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD1RE_1LA1LE_1RA0RC_1RB0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_12 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RE_0RA1LC_1RB0LF_0LC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD0LE_0LA1RC_1LB0RF_0RC0LG_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_13 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD0LA_1LE1LC_0LG0RF_---1RA_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD0RA_1RE1RC_0RG0LF_---1LA_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_14 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_15 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LD1LC_0RA0LC_---1RF_1LG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1RD1RC_0LA0RC_---1LF_1RG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_16 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LD1LC_0RA0LC_---1RF_1RG0RA_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1RD1RC_0LA0RC_---1LF_1LG0LA_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_17 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1LG0RE_1LG0RF_0LD1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD1LC_1RG0LE_1RG0LF_0RD1LE_0RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_18 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_1LC0LC_0RA0LF_0LC1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_1RC0RC_0LA0RF_0RC1LG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_0LE0LC_1LF0RG_1RA1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_0RE0RC_1RF0LG_1LA1RG_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_20 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD1LC_0RA1LC_0LF1RA_1LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD1RC_0LA1RC_0RF1LA_1RB1RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5431_21 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RA1LD_0LC1LD_0LF1RA_1LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0LA1RD_0RC1RD_0RF1LA_1RB1RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_22 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD1RF_0LB0LE_0RA0LD_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD1LF_0RB0RE_0LA0RD_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_23 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RA_1LF0LE_0LG0RA_---0LB_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LA_1RF0RE_0RG0LA_---0RB_1LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5431_24 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD0RB_1LB---_1RG0LF_1LE0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD0LB_1RB---_1LG0RF_1RE0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
