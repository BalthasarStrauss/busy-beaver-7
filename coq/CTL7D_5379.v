(* CTL7D_5379.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5379) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5379_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LA_0RF1RE_1RB1RG_---1RC_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RA_0LF1LE_1LB1LG_---1LC_0LE1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_01 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_1LE1RD_---0RF_1LC1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_1RE1LD_---0LF_1RC1LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LE_1LE1RF_0LA1LA_---1RG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RE_1RE1LF_0RA1RA_---1LG_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LG_0LE1RE_---1RF_1LG0RC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RG_0RE1LE_---1LF_1RG0LC_0RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_04 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LD_1RB1LA_0LF1RF_---1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RD1RD_1LB1RA_0RF1LF_---1LG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_05 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LD_1RB1LA_1LA1RF_---1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RD1RD_1LB1RA_1RA1LF_---1LG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_06 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD1RG_0LE1LF_---1LF_1LB0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RC_1LD1LG_0RE1RF_---1RF_1RB0RD_1LG0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_07 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD1RG_0LE1RD_---1LF_1LB0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RC_1LD1LG_0RE1LD_---1RF_1RB0RD_1LG0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5379_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA1RE_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA1LE_0RE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_09 : ~halts (TM_from_str "1RB1LC_0RC1LC_1LD0RE_0LE0RB_1LB1RF_1LA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RC_1RD0LE_0RE0LB_1RB1LF_1RA0LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5379_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LG_1RE1LG_---1RF_1LD0RE_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RG_1LE1RG_---1LF_1RD0LE_1LG0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1RE_0RE1LE_0RG0LF_---0LC_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA1LE_0LE1RE_0LG0RF_---0RC_1LC1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5379_12 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LF_1RE0LC_---1RA_1LA1RB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RF_1LE0RC_---1LA_1RA1LB_0LE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5379_13 : ~halts (TM_from_str "1RB1LC_1LB1RC_1LE0RD_1RC0RF_0LA0LC_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1LC_1RE0LD_1LC0LF_0RA0RC_1LG0RE_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5379_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0LD_1RA0LF_0RD0LE_1LC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RD0RD_1LA0RF_0LD0RE_1RC1RG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_15 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RE1LD_0RE0LD_0LA1RF_1RB0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LG_1LE1RD_0LE0RD_0RA1LF_1LB0LC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_16 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RB0RB_1RF0RG_1RD1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LB0LB_1LF0LG_1LD1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_17 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0LC1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0RC1LE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_18 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_0LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_0RG1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_19 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_0RC0RB_1RF0RG_1RB1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_0LC0LB_1LF0LG_1LB1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_20 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RB0RB_1RF0RG_0RC1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LB0LB_1LF0LG_0LC1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_21 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RB0RB_1RF0RG_1RB1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LB0LB_1LF0LG_1LB1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5379_22 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LA1RD_1RE0RB_1RF0RG_1RB0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RA1LD_1LE0LB_1LF0LG_1LB0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5379_23 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD1RG_0RE0LD_1RF1RB_1LA1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD1LG_0LE0RD_1LF1LB_1RA1LE_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5379_24 : ~halts (TM_from_str "1RB1LC_1RC1LG_0LA0RD_1RE1LD_---0RF_1RG1RC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_0RA0LD_1LE1RD_---0LF_1LG1LC_1RA1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
