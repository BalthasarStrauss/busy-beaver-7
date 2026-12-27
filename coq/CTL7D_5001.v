(* CTL7D_5001.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5001) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RC1LD_0RE0LE_1LC1LF_1RA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LC1RD_0LE0RE_1RC1RF_1LA0LD_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RF1LD_1LE0LC_1LC1RE_1LC0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LF1RD_1RE0RC_1RC1LE_1RC0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_1RE0LC_1LD0LE_0RA0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LF0RD_1LE0RC_1RD0RE_0LA0LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_03 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RG_1LE0RC_1RA0LF_0LE1LD_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LG_1RE0LC_1LA0RF_0RE1RD_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_04 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1LE_1RE1RB_1RF0RB_1LB---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD1RE_1LE1LB_1LF0LB_1RB---_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_05 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LE_1RG0LC_0RF0RA_0LG---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RE_1LG0RC_0LF0LA_0RG---_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_06 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LE_1RA0LC_0LC1LC_0RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RE_1LA0RC_0RC1RC_0LD0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_07 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_1RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_1LG0LB_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_08 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD0RB_1LE0LD_1RA0LB_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD0LB_1RE0RD_1LA0RB_1LG0LB_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_09 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1LF_1LE0LD_1RA0LB_1RG0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1RF_1RE0RD_1LA0RB_1LG0LB_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RE_0LE0LB_0RF0RA_0RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1LE_0RE0RB_0LF0LA_0LG1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_11 : ~halts (TM_from_str "1RB1RG_0LC---_1LF0RD_1RE0LG_1RC0RA_1RE1LD_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF0LD_1LE0RG_1LC0LA_1LE1RD_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_12 : ~halts (TM_from_str "1RB1RG_0LC0LA_1LD1LB_1RE---_1RA1RF_1RE0LG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_1RD1RB_1LE---_1LA1LF_1LE0RG_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_13 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RE1LD_1LB0RA_1RF---_0LA1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_1LE1RD_1RB0LA_1LF---_0RA1LA_1RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_14 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LD0RD_1LE0RG_0LF0LE_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_0RD0LD_1RE0LG_0RF0RE_1LG0LB_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_15 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RA0RD_1LE0RC_0LF0LE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LA0LD_1RE0LC_0RF0RE_1LG0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_16 : ~halts (TM_from_str "1RB1RG_0LC1LB_---1LD_1LE0LF_1RD0LB_0LE1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_---1RD_1RE0RF_1LD0RB_0RE1LG_0LF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_17 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RD0RC_1LE0LB_1LF0LE_1RB0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LD0LC_1RE0RB_1RF0RE_1LB0RC_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_18 : ~halts (TM_from_str "1RB1RG_0LC1RC_---0RD_1RE1RB_1LF1RB_1LG0LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_---0LD_1LE1LB_1RF1LB_1RG0RF_1LA0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_19 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RG0LD_1RA1LE_0LF0RB_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_0LG0RD_1LA1RE_0RF0LB_1RD0RF_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_20 : ~halts (TM_from_str "1RB1RG_0LC1RC_1RD0RC_1LE1RB_1LF0LE_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_1LD0LC_1RE1LB_1RF0RE_1LA0RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5001_21 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RA1LD_0RB0LE_1LA0LF_1RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1LA1RD_0LB0RE_1RA0RF_1LC1RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5001_22 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RD0RC_1LE1RB_1LF0LE_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1LD0LC_1RE1LB_1RF0RE_1LA0RC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_23 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LE0RD_1LB---_1RF0LE_1RA1RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LG_1RE0LD_1RB---_1LF0RE_1LA1LD_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5001_24 : ~halts (TM_from_str "1RB1RG_0LC1RG_1LE0RD_1LB---_1RF0LE_1RA1RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LG_1RE0LD_1RB---_1LF0RE_1LA1LD_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
