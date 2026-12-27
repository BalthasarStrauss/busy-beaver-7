(* CTL7D_4939.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4939) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_00 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_---1LE_0RF0RF_0LG0LF_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_---1RE_0LF0LF_0RG0RF_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_01 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_0LF0LE_1RD1RD_---0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_0RF0RE_1LD1LD_---0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_02 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_1LF0LE_0LG1RD_---0RD_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_1RF0RE_0RG1LD_---0LD_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_03 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LE0RD_1LB0RE_1RF0LE_1RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LD_1RE0LD_1RB0LE_1LF0RE_1LA1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_04 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1RA_1LE1RC_1RG0LF_1LE0LE_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF1LA_1RE1LC_1LG0RF_1RE0RE_0LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_05 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RF1RE_---1LF_0RA1RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LF1LE_---1RF_0LA1LG_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_06 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1LF0RD_1RG0LF_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1RF0LD_1LG0RF_0RC1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_07 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA---_1RF0RD_0LF1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA---_1LF0LD_0RF1RG_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_08 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA---_1LG0RF_1RA1RC_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA---_1RG0LF_1LA1LC_1RF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_09 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_1RA1RG_1LF0RD_1LD0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA0RB_1LA1LG_1RF0LD_1RD0RF_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0LB_1RE---_1RB1RD_1LG0RD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA0RB_1LE---_1LB1LD_1RG0LD_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_11 : ~halts (TM_from_str "1RB1RD_1LC1LB_0LD0LC_0RE1RG_0LF---_1RF0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0RD0RC_0LE1LG_0RF---_1LF0LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_12 : ~halts (TM_from_str "1RB1RD_1LC1LD_0RF1RA_1LE0LG_0LB0RB_1LA1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0LF1LA_1RE0RG_0RB0LB_1RA1LC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_13 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE1RD_0LF0RE_1LF1RG_1LB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LE1LD_0RF0LE_1RF1LG_1RB1RE_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_14 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LC0RF_1LB0RB_1RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LA0RB_0RC0LF_1RB0LB_1LG1LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_15 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_0RG1RE_1RA0LC_0LB0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_0LG1LE_1LA0RC_0RB0LC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_16 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LD_0RE0LG_1LB1RE_1RA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RD_0LE0RG_1RB1LE_1LA0RB_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_17 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LD_0RE1LG_1LB1RE_1RA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RD_0LE1RG_1RB1LE_1LA0RB_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4939_18 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LG0LD_1LE0LC_1RF0RB_0LE1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RG0RD_1RE0RC_1LF0LB_0RE1LE_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LA0LD_0LE0RA_0LF1LD_0LC0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RA0RD_0RE0LA_0RF1RD_0RC0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_20 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RD1LD_1RE0LC_1RA0LF_1RE1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LD1RD_1LE0RC_1LA0RF_1LE1RA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_21 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1LC_1RE0LC_0LE1RF_0RG0RD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1RC_1LE0RC_0RE1LF_0LG0LD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_22 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RA_1LE0LD_0LF0LE_1RG1LA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LA_1RE0RD_0RF0RE_1LG1RA_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_23 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RA_1LE0LD_0LF0LG_1RF0RB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LA_1RE0RD_0RF0RG_1LF0LB_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4939_24 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RA_---0LC_1RG1LF_0LE1LE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD1LA_---0RC_1LG1RF_0RE1RE_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
