(* CTL7D_5363.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5363) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5363_00 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RD1LB_---0RA_1LC0RF_0RE1RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LD1RB_---0LA_1RC0LF_0LE1LG_0RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_01 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LD1RG_1LA1LE_---1LF_1RA0LC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_0RD1LG_1RA1RE_---1RF_1LA0RC_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LD_---0LE_0LF1LE_1RA0RG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RD_---0RE_0RF1RE_1LA0LG_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_03 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LF_0RA1LE_---0RF_1LC1RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0RF_0LA1RE_---0LF_1RC1LF_1LA0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_04 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD0LE_---0LE_0LF1LE_1RA0RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD0RE_---0RE_0RF1RE_1LA0LG_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD0RE_0LF0LE_1RA0LF_1LB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RD0LE_0RF0RE_1LA0RF_1RB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_06 : ~halts (TM_from_str "1RB1RB_0LC0RG_0LA1LD_1LE1LC_1RF0LE_0RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LG_0RA1RD_1RE1RC_1LF0RE_0LC1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5363_07 : ~halts (TM_from_str "1RB1RB_0RC1RA_0RD1LD_1LE0LG_1LF1LB_1LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LA_0LD1RD_1RE0RG_1RF1RB_1RG---_0LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5363_08 : ~halts (TM_from_str "1RB1RB_0RC1RA_0RD1LD_1LE0LG_1LF1RB_1LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LA_0LD1RD_1RE0RG_1RF1LB_1RG---_0LB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_09 : ~halts (TM_from_str "1RB1RB_0RC1RC_1RD1RA_1RE0RG_1LF1LE_1LB0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LC_1LD1LA_1LE0LG_1RF1RE_1RB0RE_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_10 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1LG1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1RG_1LA0LF_0RG1LB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1LG_1RA0RF_0LG1RB_1LA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_12 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_0LE1LD_1LF0LF_0RG1LB_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_0RE1RD_1RF0RF_0LG1RB_1LA1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_13 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_1RA1LE_0LF1LE_1LA0LG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_1LA1RE_0RF1RE_1RA0RG_0LD1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_14 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RF1LD_0LE1LD_1LF0LG_1RB---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LF1RD_0RE1RD_1RF0RG_1LB---_0LC1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_15 : ~halts (TM_from_str "1RB1RB_1LC1LE_---1LD_0LE1LD_1LA0LF_0RG1LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RE_---1RD_0RE1RD_1RA0RF_0LG1RB_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5363_16 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RC_1RE0LC_---0RF_1RG1RA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1LC_1LE0RC_---0LF_1LG1LA_1LE0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_17 : ~halts (TM_from_str "1RB1RC_0LA0LE_0LD1LC_1RG1LA_---1RF_0RD0LB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_0RD1RC_1LG1RA_---1LF_0LD0RB_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_18 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD1LC_1RE1LA_1RA1RF_---0RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD1RC_1LE1RA_1LA1LF_---0LG_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_19 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RA0LD_1LE1RF_1LC1LE_0LA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_0LA0RD_1RE1LF_1RC1RE_0RA0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_20 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LD_1RE1LF_1LF1RF_0RA0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD0RD_1LE1RF_1RF1LF_0LA0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_21 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD0LA_1LE1LA_1RC0RF_---1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD0RA_1RE1RA_1LC0LF_---1LG_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_22 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RF_1LE0LC_0RA0LD_1RC1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LF_1RE0RC_0LA0RD_1LC1LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_23 : ~halts (TM_from_str "1RB1RC_1LA0LD_---0RD_0LE1RA_1LF1LE_1RD0LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_---0LD_0RE1LA_1RF1RE_1LD0RG_0RE0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5363_24 : ~halts (TM_from_str "1RB1RC_1LC0LC_1LD0RB_1RE1LB_---1RF_1RA1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_1RD0LB_1LE1RB_---1LF_1LA1LG_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
