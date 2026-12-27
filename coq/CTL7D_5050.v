(* CTL7D_5050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5050) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_00 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD0LG_1LC1LA_1LF1RE_1LD0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD0RG_1RC1RA_1RF1LE_1RD0LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_01 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA0RF_1RA0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA0LF_1LA0LG_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA0RF_1RA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA0LF_1LA1LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_03 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0RB_---1LE_0LD0LA_0RF1RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0LB_---1RE_0RD0RA_0LF1LG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_04 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD1LA_1LE0RF_1LC1RE_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LC_1LD1RA_1RE0LF_1RC1LE_1LG0RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_05 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD0RB_1RE0RC_1LF1RG_0LC0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RF_1LD0LB_1LE0LC_1RF1LG_0RC0RB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_06 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD0RB_1LE0LE_1RC1LF_1LD0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LG_1LD0LB_1RE0RE_1LC1RF_1RD0LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0LD0RE_0LE1LD_1RF0LF_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_0RD0LE_0RE1RD_1LF0RF_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_08 : ~halts (TM_from_str "1RB0LC_0LC0RB_0LE0RD_1RC1RD_1RA1LF_1LA0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LB_0RE0LD_1LC1LD_1LA1RF_1RA0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5050_09 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE0LB_1LA0LE_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE0RB_1RA0RE_1LB0LG_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_10 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LB_1LE1LF_1RF1LD_1LA0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0RD0RB_1RE1RF_1LF1RD_1RA0LG_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RA_0LE0LF_1LA1LF_1LG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LA_0RE0RF_1RA1RF_1RG---_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0LF_1RE1RA_1LA0RG_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD0RF_1LE1LA_1RA0LG_1RA1LG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5050_13 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD0RE_1LE0RC_0RG0LF_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1LD0LE_1RE0LC_0LG0RF_1RA0RF_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD---_1RE0LG_1LF0RA_0RD1LE_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD---_1LE0RG_1RF0LA_0LD1RE_1LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5050_15 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LE1RA_0RG0LA_0RD1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RE1LA_0LG0RA_0LD1RC_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5050_16 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0LB_1LA0LE_1RG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0RB_1RA0RE_1LG0RE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5050_17 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0LB_1LA0LE_1RG0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0RB_1RA0RE_1LG0RE_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_18 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LA_1RE---_0RF0LF_1LF0LA_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD1RA_1LE---_0LF0RF_1RF0RA_0LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_19 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1RF_0LE0LA_1LF1LE_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD1LF_0RE0RA_1RF1RE_1LA0RF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_20 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0RG_1RF1RD_1LC1RA_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0LG_1LF1LD_1RC1LA_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5050_21 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD0LF_1RE---_1RB1RD_1LG0RD_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD0RF_1LE---_1LB1LD_1RG0LD_0RC0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5050_22 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0RC_1RB1RF_0RB0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA0LC_1LB1LF_0LB0RD_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE1RB_1LA0LA_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE1LB_1RA0RA_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5050_24 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE1RB_1LA0LA_1RG1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE1LB_1RA0RA_1LG1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
