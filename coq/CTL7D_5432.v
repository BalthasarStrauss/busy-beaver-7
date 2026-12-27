(* CTL7D_5432.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5432) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_00 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RA_1LF0LE_1RB0LC_1LG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0LA_1RF0RE_1LB0RC_1RG1RD_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5432_01 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD0RA_1RD1LC_1LF---_---0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_0RD0LA_1LD1RC_1RF---_---0RG_0RC0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5432_02 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RC_0LE0LC_0RF0RA_1RA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LC_0RE0RC_0LF0LA_1LA1LF_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_03 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1LF_0LE0RB_1RC1LD_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1RF_0RE0LB_1LC1RD_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_04 : ~halts (TM_from_str "1RB1RF_0RC1LC_1LD0RA_0LE0RB_1LB1RE_0LE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1RD0LA_0RE0LB_1RB1LE_0RE0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_05 : ~halts (TM_from_str "1RB1RF_1LB1LC_1RD1RE_1RA0RD_0LB1LE_---1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_1LD1LE_1LA0LD_0RB1RE_---1LG_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_06 : ~halts (TM_from_str "1RB1RF_1LB1LC_1RD1RE_1RA0RD_0LB1LE_---1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_1LD1LE_1LA0LD_0RB1RE_---1LG_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5432_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB1LD_1LE0LB_0RD0LG_0RB1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB1RD_1RE0RB_0LD0RG_0LB1LE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5432_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA1LG_1RF1RE_0LD1RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---1RD_1RA1RG_1LF1LE_0RD1LA_1LE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE1RD_0RC0RB_1RB1LC_1RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE1LD_0LC0LB_1LB1RC_1LA0LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE1RD_1RA0RB_1RB1LC_0LC0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE1LD_1LA0LB_1LB1RC_0RC0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5432_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA1LD_0RE0LF_0RA1RA_0LG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RA1RD_0LE0RF_0LA1LA_0RG0RB_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5432_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RE0LC_0LD1RB_1LB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LE0RC_0RD1LB_1RB0LG_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_13 : ~halts (TM_from_str "1RB1RG_0LB0RC_1LD1RA_1RE1LD_---0LF_1RC1LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1RD1LA_1LE1RD_---0RF_1LC1RG_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_14 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RD1LB_1RE1RD_0RA0RF_1RD1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LD1RB_1LE1LD_0LA0LF_1LD1LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_15 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RE1LD_1LC1LB_1RA1RF_---0RE_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LE1RD_1RC1RB_1LA1LF_---0LE_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5432_16 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RC1LB_1RA1RE_1LF---_---0LG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LC1RB_1LA1LE_1RF---_---0RG_0RB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5432_17 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RD1LB_1RC0LG_1RA1RF_1LD---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LD1RB_1LC0RG_1LA1LF_1RD---_0RB0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_18 : ~halts (TM_from_str "1RB1RG_1LC---_0RG0LD_1LE0RA_1LF1LE_1LC1LD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LG0RD_1RE0LA_1RF1RE_1RC1RD_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5432_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0RC0LF_1RA0LE_1LD0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0LC0RF_1LA0RE_1RD0RA_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0RA0LE_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_21 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE1LD_0LC0LB_0RF1RC_1LE1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LE1RD_0RC0RB_0LF1LC_1RE1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_22 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF1LD_1LE---_1LF0RF_0LG1LB_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF1RD_1RE---_1RF0LF_0RG1RB_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_23 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RD0LD_0RA1RD_1LF1LE_0RA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LD0RD_0LA1LD_1RF1RE_0LA0RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5432_24 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LF0LD_1LE0LB_0LB0RA_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1RF0RD_1RE0RB_0RB0LA_0LG---_1LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
