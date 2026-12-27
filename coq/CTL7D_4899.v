(* CTL7D_4899.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4899) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_00 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_0RE1LA_0LA1RF_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RD1RC_0LE1RA_0RA1LF_---0LG_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_0RE1LA_0LG1RF_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RD1RC_0LE1RA_0RG1LF_---0LG_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4899_02 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RD0RB_1LE0RG_1LA0LE_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_0LD0LB_1RE0LG_1RA0RE_1LB1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LD1LC_0RE0LF_0RA1RE_0LC1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RD1RC_0LE0RF_0LA1LE_0RC1LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_0LE1LD_1RF1LE_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_0RE1RD_1LF1RE_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_0RB1LE_0LF1LE_0LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_0LB1RE_0RF1RE_0RD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_06 : ~halts (TM_from_str "1RB0LD_0LC1RG_1RD1LC_1RE1LD_0RB1LF_0LE0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1LD1RC_1LE1RD_0LB1RF_0RE0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_07 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD1RF_1LE1LE_0LA0LE_1LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1LD1LF_1RE1RE_0RA0RE_1RG---_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4899_08 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LB1LC_0RE1LF_1RA1LG_1LA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RB1RC_0LE1RF_1LA1RG_1RA1RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_09 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LE_1LA0LF_1RB1LA_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RE_1RA0RF_1LB1RA_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1LA_1LA1LD_0RF0LA_---0RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD1RA_1RA1RD_0LF0RA_---0LG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_1LF1LG_1RB1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0RA_1RE1LC_1RF1RG_1LB1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RA_1LE1LD_0LA1LC_---1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LA_1RE1RD_0RA1RC_---1LG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_13 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RC_1LE1LA_0LA1RC_1LD0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LC_1RE1RA_0RA1LC_1RD0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_14 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1RF_1LE1LE_0LA0LE_1RG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1LD1LF_1RE1RE_0RA0RE_1LG1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_15 : ~halts (TM_from_str "1RB0LD_0RC1LC_1RD1RF_1LE1LE_0LA0LE_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1LD1LF_1RE1RE_0RA0RE_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RA_1LA0LD_1RF---_1RG0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD1LA_1RA0RD_1LF---_1LG0RB_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RA_1LA0LD_1RF---_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD1LA_1RA0RD_1LF---_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_18 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RA_1LE1LG_0LA1LA_1LE1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LA_1RE1RG_0RA1RA_1RE1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_19 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4899_20 : ~halts (TM_from_str "1RB0LD_1LC0LE_0LD0LC_1RE0LG_1RF1RF_0RA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_0RD0RC_1LE0RG_1LF1LF_0LA---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4899_21 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LB_0RE0RC_1RA0RG_0LA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RB_0LE0LC_1LA0LG_0RA1LB_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4899_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LC_1RE0LG_0RF---_1LA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RC_1LE0RG_0LF---_1RA---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4899_23 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LC_1RE0LG_1RF---_0RA---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RC_1LE0RG_1LF---_0LA---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4899_24 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LC_1RE1LG_0RF0RF_1LA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RC_1LE1RG_0LF0LF_1RA---_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
