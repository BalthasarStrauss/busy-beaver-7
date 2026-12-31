(* CTL7D_7039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7039) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_00 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RD1LB_0LA1RE_1RE0RF_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LD1RB_0RA1LE_1LE0LF_---0LG_1RD1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RG0RD_1LC1LE_1LF1LB_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LG0LD_1RC1RE_1RF1RB_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE0RF_0RA0LF_1LD0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE0LF_0LA0RF_1RD0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_03 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD1LC_1LE0RE_1RF0LC_1RF1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD1RC_1RE0LE_1LF0RC_1LF1LA_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_04 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RD_1LD1LE_1RF1LB_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LD_1RD1RE_1LF1RB_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_0RA1LD_1LC0RG_1RC0RF_0RD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0LA1RD_1RC0LG_1LC0LF_0LD1LF_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_06 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LA1RD_0RE---_0RG0RF_0RC1LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RA1LD_0LE---_0LG0LF_0LC1RA_1LA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD1RE_1LE0LE_1RF0LA_0RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD1LE_1RE0RE_1LF0RA_0LB1RD_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LD_0RF0LE_1RG0LC_0RB---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RD_0LF0RE_1LG0RC_0LB---_1LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RC_1LA0RB_1LF0LA_---0LG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LC_1RA0LB_1RF0RA_---0RG_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7039_10 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1LC_1RE1RB_1LA0LE_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1RC_1LE1LB_1RA0RE_0LG0RE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_11 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1RG0LE_1LA0RF_1RE1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1LG0RE_1RA0LF_1LE1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA0LB_1LD1LA_0LA1RF_0RG0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA0RB_1RD1RA_0RA1LF_0LG0LF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_0RC1LC_1RF0LD_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_0LC1RC_1LF0RD_0LG0RF_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7039_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LF1LA_---0RE_0RF0LA_1RA0RG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RF1RA_---0LE_0LF0RA_1LA0LG_1RF0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RA1LA_1LD0RB_1LC0LF_---1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LA1RA_1RD0LB_1RC0RF_---1RG_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_16 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LF_0RC0LE_0LD0LF_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1RF_0LC0RE_0RD0RF_1RA1RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RG_1LA0LG_0LD1LE_1RC---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LG_1RA0RG_0RD1RE_1LC---_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_18 : ~halts (TM_from_str "1RB1LF_1RC1RB_0RD0RD_1LE1RC_1LA1LE_1LG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_0LD0LD_1RE1LC_1RA1RE_1RG1RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_19 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RE0LD_1LC1LD_---1RF_0RA1RB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LE0RD_1RC1RD_---1LF_0LA1LB_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_20 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1RE_0RA1LD_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1LE_0LA1RD_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_21 : ~halts (TM_from_str "1RB1RB_1LC0LF_1LD1LC_1RE0LB_---1RF_1LE0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_1RD1RC_1LE0RB_---1LF_1RE0LG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_22 : ~halts (TM_from_str "1RB1RB_1RC---_1RD1RG_0RE0RA_0RF1LC_1LB1RD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD1LG_0LE0LA_0LF1RC_1RB1LD_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_23 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_1RF0LC_1LA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_1LF0RC_1RA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7039_24 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RD1RE_1RE0LA_1LE0RF_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1LD1LE_1LE0RA_1RE0LF_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
