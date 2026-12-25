(* CTL7D_346.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 346) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_00 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LB0RD_0RG1RE_1LA0RD_---0LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RB0LD_0LG1LE_1RA0LD_---0RA_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_01 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LC0RD_1RG1RE_1LA0RD_---0LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RC0LD_1LG1LE_1RA0LD_---0RA_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_02 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LG1RD_0RB1LA_1RF0LD_0RC---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RG1LD_0LB1RA_1LF0RD_0LC---_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_03 : ~halts (TM_from_str "1RB0LE_1LC1LG_---0LD_1LE0LA_1RF1RC_0RG0RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_---0RD_1RE0RA_1LF1LC_0LG0LE_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_04 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0LC_0RE0LA_1LB0LF_1RF0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD0RC_0LE0RA_1RB0RF_1LF0LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_05 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0LC_0RE0LA_1LB0LF_1RF0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD0RC_0LE0RA_1RB0RF_1LF0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_06 : ~halts (TM_from_str "1RB0LE_1LC1LG_1LD0RD_1LE0LB_1RF1RE_1LG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1RD0LD_1RE0RB_1LF1LE_1RG0LE_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_07 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_0RA0LA_0LF0RG_0RF1LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_---1RD_0LA0RA_0RF0LG_0LF1RG_0RD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_08 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RA1LD_1LB1LG_1RF1LE_0RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LA1RD_1RB1RG_1LF1RE_0LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_09 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LF1LD_1LA1RF_---0RF_0RG0LF_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RF1RD_1RA1LF_---0LF_0LG0RF_0RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_346_10 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RB0LD_1LA1RC_0LC1LF_1LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LB0RD_1RA1LC_0RC1RF_1RG1RC_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_346_11 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0LD_1LA0RF_0LA1LF_0RG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0RD_1RA0LF_0RA1RF_0LG---_1RB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_12 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA1LD_0RA1RG_1LF---_1LC1LF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA1RD_0LA1LG_1RF---_1RC1RF_0LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_13 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA1LD_0RA1RG_1LF---_1LC1LF_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA1RD_0LA1LG_1RF---_1RC1RF_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_14 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA1LD_0RA1RG_1LF---_1LC1LF_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA1RD_0LA1LG_1RF---_1RC1RF_1RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_15 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0LB_1RE0LF_0RA1RF_0LB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0RB_1LE0RF_0LA1LF_0RB0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_16 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RE1LD_0LB0LA_1RG0LF_1RD1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LE1RD_0RB0RA_1LG0RF_1LD1RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_17 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1LA_0RB1RA_1RF1LE_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RD1RA_0LB1LA_1LF1RE_---1RG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_346_18 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LG1LA_1RA0RE_0LF0LC_0RD0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RG1RA_1LA0LE_0RF0RC_0LD0RD_---1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_346_19 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LD_1RE0RF_1LA1RB_0RG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RD_1LE0LF_1RA1LB_0LG0LE_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_---0RE_1LB1RF_0LA1RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_---0LE_1RB1LF_0RA1LG_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_21 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA1LC_0RE1RD_1RF0LG_0RA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA1RC_0LE1LD_1LF0RG_0LA---_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_22 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LB_1LA0RD_0LF0LA_0LG1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1RB_1RA0LD_0RF0RA_0RG1RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_346_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LE0LD_1RE0RF_1LA1RB_0RG0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RE0RD_1LE0LF_1RA1LB_0LG0LE_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_346_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RG1RB_1LA1RC_---0LF_1LD1LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LG1LB_1RA1LC_---0RF_1RD1RE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
