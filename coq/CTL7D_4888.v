(* CTL7D_4888.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4888) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_00 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RF_1RE0LB_0RD1RC_0LA0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LF_1LE0RB_0LD1LC_0RA0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_01 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD0RA_0LE0LF_1LB1RE_1LD1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD0LA_0RE0RF_1RB1LE_1RD1RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_02 : ~halts (TM_from_str "1RB1RG_0RC0LF_0LD1RF_1LE1LE_0LA0LD_1LD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0RD1LF_1RE1RE_0RA0RD_1RD1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC1RD_---1LE_1RB0LF_1RG0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RC1LD_---1RE_1LB0RF_1LG0RE_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_04 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA1RC_0RE0RG_0LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA1LC_0LE0LG_0RF---_0RF0RA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1LC_1LE0LC_0RA1LF_1LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1RC_1RE0RC_0LA1RF_1RB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD---_0LE1RG_0LB1LE_0LD0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD---_0RE1LG_0RB1RE_0RD0RF_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_07 : ~halts (TM_from_str "1RB1RG_0RC1LA_1RD1RA_1LE0RF_0LD1LE_1RB---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RA_1LD1LA_1RE0LF_0RD1RE_1LB---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_08 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RB_1LE0LC_1RC0LD_0RA0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LB_1RE0RC_1LC0RD_0LA0LA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_09 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD0LE_0LE0LC_0RA1RF_0LD---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LG_1RD0RE_0RE0RC_0LA1LF_0RD---_1LE0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_10 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RE0LD_1LB1LB_0RF1RE_---1RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LE0RD_1RB1RB_0LF1LE_---1LA_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_11 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1LD_1LE1LD_1RF0LE_1RA1LG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1RD_1RE1RD_1LF0RE_1LA1RG_0LE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_12 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1LD_1LE1LD_1RF0LE_1RA1RA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1RD_1RE1RD_1LF0RE_1LA1LA_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_13 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1RD_1LE1LD_1RF0LE_1RA1RA_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1LD_1RE1RD_1LF0RE_1LA1LA_0LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4888_14 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE1LD_1LB0RA_1LB1RF_0RE1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE1RD_1RB0LA_1RB1LF_0LE1LA_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_15 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RA---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LA---_1LC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_16 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LF0LD_0RE1RF_1LC---_0RA1LB_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RF0RD_0LE1LF_1RC---_0LA1RB_1LD0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_17 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD1RC_0LF0LE_0RB0LB_1RF1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1RD1LC_0RF0RE_0LB0RB_1LF1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4888_18 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RA0RD_0RE0LD_1LF0RG_0LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LA0LD_0LE0RD_1RF0LG_0RB0RF_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4888_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE1LD_1LF0LB_1RG0RC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE1RD_1RF0RB_1LG0LC_0LD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_1LE0LF_1LF1RG_1RA0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_1RE0RF_1RF1LG_1LA0RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4888_21 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE1LD_1LE1LC_0RF0LB_0RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE1RD_1RE1RC_0LF0RB_0LA1LF_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_22 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD0LC_1LE1RF_1RA0LE_1LE0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD0RC_1RE1LF_1LA0RE_1RE0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4888_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RG1LD_1LE0LB_1LA0RD_0LD1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LG1RD_1RE0RB_1RA0LD_0RD1LA_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4888_24 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RG0LD_1RE0RD_1LF0LE_---0LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1LG0RD_1LE0LD_1RF0RE_---0RC_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
