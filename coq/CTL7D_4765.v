(* CTL7D_4765.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4765) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4765_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0LG_0RE1LA_1LC0RF_1RE1RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD0RG_0LE1RA_1RC0LF_1LE1LF_0RD0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_01 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RF_1LE0LE_0LA1RE_0RG0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LF_1RE0RE_0RA1LE_0LG0LF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD0RG_1LE0LE_---1LF_1RB1RD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD0LG_1RE0RE_---1RF_1LB1LD_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LD0LG_1LE1LA_1RF1RC_1RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RD0RG_1RE1RA_1LF1LC_1LB1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC1LC_0LF0RF_0LG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC1RC_0RF0LF_0RG1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_0LE1RB_1RB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RC0RA_0RE1LB_1LB1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_06 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LD0RF_1LE0LA_0RF1LG_1LA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RD0LF_1RE0RA_0LF1RG_1RA1LF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_07 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RF_---0LE_1LA1LA_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LF_---0RE_1RA1RA_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_08 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RE_0RF0LA_1RC1LA_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LE_0LF0RA_1LC1RA_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4765_09 : ~halts (TM_from_str "1RB1LE_0LC0RC_0RF0RD_1RE1LA_1LA0LA_0LG---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_0LF0LD_1LE1RA_1RA0RA_0RG---_0RG0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_---1LD_1LA1LD_1RF0LD_1RG1LF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_---1RD_1RA1RD_1LF0RD_1LG1RF_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1RD_1LA1RG_1LA0LA_---0RD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_0LA1LD_1RA1LG_1RA0RA_---0LD_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LA0RG_0LA0LC_0RC1RD_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RA0LG_0RA0RC_0LC1LD_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_13 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RD0LB_1RA1RE_1RF0RD_1RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1LD0RB_1LA1LE_1LF0LD_1LD1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD0LB_1RE1LD_0LC1RF_1RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD0RB_1LE1RD_0RC1LF_1LG0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1LE0LA_1RF---_1LB0RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1RE0RA_1LF---_1RB0LG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4765_17 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RD_0LA0RF_1RC0LE_1LA---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0LD_0RA0LF_1LC0RE_1RA---_1RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_18 : ~halts (TM_from_str "1RB1LE_1RC1RF_0RD0RE_1RE1RB_1LF0LA_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0LD0LE_1LE1LB_1RF0RA_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_19 : ~halts (TM_from_str "1RB1LF_0LC0LF_1RE0RD_1LE1LA_0RF0RG_1LB1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RF_1LE0LD_1RE1RA_0LF0LG_1RB1LD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_20 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RB1LA_1RE0LG_0RB1RE_---0LC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1LB1RA_1LE0RG_0LB1LE_---0RC_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_21 : ~halts (TM_from_str "1RB1LF_0RC0LE_0RD---_1LA1RG_0RD1RD_0LG1LB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_0LD---_1RA1LG_0LD1LD_0RG1RB_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_22 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1RC_1RE---_1LA1RG_0LC0LA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1LC_1LE---_1RA1LG_0RC0RA_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4765_23 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RB_1LB0LG_1LC0LA_---1LD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LB_1RB0RG_1RC0RA_---1RD_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4765_24 : ~halts (TM_from_str "1RB1LF_0RC1RC_1LD1RB_0LE1RD_0LA1LE_0LG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1RD1LB_0RE1LD_0RA1RE_0RG0RC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
