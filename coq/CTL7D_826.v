(* CTL7D_826.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 826) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_00 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RA_0RE0LF_1LF---_0LA0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LA_0LE0RF_1RF---_0RA0RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_01 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RA_1RE0LF_0RF---_0LG0LE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LA_1LE0RF_0LF---_0RG0RE_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_02 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RA_1RE0LF_0RF---_0LG0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LA_1LE0RF_0LF---_0RG0RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_826_03 : ~halts (TM_from_str "1RB1LA_0RC1LC_0RD0LA_1LD0LE_1RF0LG_1RB---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_0LD0RA_1RD0RE_1LF0RG_1LB---_1RE0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_04 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_0LE1RF_1LB1RE_---1RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_0RE1LF_1RB1LE_---1LG_1RE0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_05 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_0LE1RF_1LB1RE_---1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_0RE1LF_1RB1LE_---1LG_1LE0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_06 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LB1RE_---1RF_1RG0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_1RB1LE_---1LF_1LG0LG_1RB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_826_07 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LB1RE_0LG1RF_1LG0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_1RB1LE_0RG1LF_1RG0RF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_08 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LE1RE_1LB0LF_0LG1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_1RE1LE_1RB0RF_0RG1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_09 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LC_1RE1RG_0LB0RF_1RC---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RC_1LE1LG_0RB0LF_1LC---_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_10 : ~halts (TM_from_str "1RB1LA_0RC1LD_0RD0RE_1LD0LA_1LD1RF_0RG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_0LD0LE_1RD0RA_1RD1LF_0LG1LE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_11 : ~halts (TM_from_str "1RB1LA_0RC1LD_0RD1RE_1LE0LF_0LA1RF_1RG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_0LD1LE_1RE0RF_0RA1LF_1LG0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_12 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA0RB_1RC1LE_1RD1LF_0LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1RA0LB_1LC1RE_1LD1RF_0RA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_13 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0RD_1LE1LF_0LA1RF_1RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1RD0LD_1RE1RF_0RA1LF_1LG0RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_14 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0LA_1RE0RF_1LC1RG_1RB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0RA_1LE0LF_1RC1LG_1LB0RE_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_826_15 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0RF_0RE0LA_1LC---_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0LF_0LE0RA_1RC---_0RF0LG_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_826_16 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0RF_0RE0LA_1LC---_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0LF_0LE0RA_1RC---_0RF0LG_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_826_17 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0RF_1RE0LA_0LA---_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0LF_1LE0RA_0RA---_0RF0LG_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_826_18 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0RF_1RE0LA_0LA---_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0LF_1LE0RA_0RA---_0RF0LG_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_826_19 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0RF_1RE0LA_1LF---_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0LF_1LE0RA_1RF---_0RF0LG_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_20 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD0RG_0RE0LA_1LF---_1RA0LE_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1LD0LG_0LE0RA_1RF---_1LA0RE_0RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_21 : ~halts (TM_from_str "1RB1LA_0RC1LE_0RD0LA_1LE1RF_0LC0LE_1RG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0LD0RA_1RE1LF_0RC0RE_1LG1LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_22 : ~halts (TM_from_str "1RB1LA_0RC1LE_0RD0LB_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0LD0RB_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_23 : ~halts (TM_from_str "1RB1LA_0RC1LE_0RD0RD_1LE1RF_1LD0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0LD0LD_1RE1LF_1RD0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_826_24 : ~halts (TM_from_str "1RB1LA_0RC1LE_0RD0RD_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0LD0LD_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
