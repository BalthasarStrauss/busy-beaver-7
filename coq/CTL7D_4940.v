(* CTL7D_4940.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4940) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_1RD0RG_1LE0LE_---1LA_1RB1LD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1LD0LG_1RE0RE_---1RA_1LB1RD_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_01 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LD0RE_1LB1RE_0LA1RG_0LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_0RD0LE_1RB1LE_0RA1LG_0RA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4940_02 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0LE_---0LC_1LF0RA_1LA0LF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0RE_---0RC_1RF0LA_1RA0RF_1LB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_03 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD0RE_1RA1LC_1LF0LG_---0LD_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD0LE_1LA1RC_1RF0RG_---0RD_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_04 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RB1LD_1LE1LC_1RA1RF_0LD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_1LB1RD_1RE1RC_1LA1LF_0RD0RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_05 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0RD_0RA1LE_1RF0LF_0LD1LG_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0LD_0LA1RE_1LF0RF_0RD1RG_0RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_06 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LA1RC_0LC0RG_1LF0RE_0LF0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RA1LC_0RC0LG_1RF0LE_0RF0RA_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_07 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RF_1LA1LD_0LD1LE_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LF_1RA1RD_0RD1RE_1LG0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD0LB_1RE0RD_1RG1LF_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LD0RB_1LE0LD_1LG1RF_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_09 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD0LB_0RA1LF_1RD0RC_0LG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD0RB_0LA1RF_1LD0LC_0RG1LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_10 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD0LB_0RA1LF_1RD0RC_1LG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD0RB_0LA1RF_1LD0LC_1RG1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4940_11 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LB_0LG0LA_0RF---_0RG1RD_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RB_0RG0RA_0LF---_0LG1LD_0RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4940_12 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LA0LB_1LF0RE_1RA1RG_1LE0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RA0RB_1RF0LE_1LA1LG_1RE0RF_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_13 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RA1LD_0LC1LG_1RG1RF_0RA---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LA1RD_0RC1RG_1LG1LF_0LA---_0RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4940_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_---1RE_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_---1LE_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4940_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RD0LB_1RA1RD_1RA---_1LG0RE_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LD0RB_1LA1LD_1LA---_1RG0LE_0RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4940_16 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_1RC0LF_1RA---_1LG0RC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_1LC0RF_1LA---_1RG0LC_0RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4940_17 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1RE1RF_1RA---_0LB0LF_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1LE1LF_1LA---_0RB0RF_1RF0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA1LD_0LC1LF_1RF0RG_0LD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA1RD_0RC1RF_1LF0LG_0RD0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA1LD_0LC1LF_1RF1RG_0LD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA1RD_0RC1RF_1LF1LG_0RD0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB1LD_1LE---_1LF0LF_1LG0RC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LB1RD_1RE---_1RF0RF_1RG0LC_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RA1RF_0LF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LA1LF_0RF1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_1LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_23 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA1LD_1LC0LC_0RG0LF_1RE0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RA1RD_1RC0RC_0LG0RF_1LE0LA_---1LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4940_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_0LE0RB_0RC1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_0RE0LB_0LC1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
