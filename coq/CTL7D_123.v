(* CTL7D_123.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 123) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_00 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0RD_1LE0RG_1LG0LA_---1RD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD0LD_1RE0LG_1RG0RA_---1LD_1LF1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_01 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1LC_1RE0RG_0LA1LF_---1LE_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1RC_1LE0LG_0RA1RF_---1RE_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_02 : ~halts (TM_from_str "1RB1LA_1RC0LG_0LC0RD_1LE0RF_0LF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_0RC0LD_1RE0LF_0RF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_03 : ~halts (TM_from_str "1RB1LA_1RC0LG_0LC0RD_1LE0RF_1LF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_0RC0LD_1RE0LF_1RF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LE_1LE1RG_1LF0LC_0RA1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LB_0LD0RE_1RE1LG_1RF0RC_0LA1LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LE_1LE1RG_1LF0LC_1RB1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LB_0LD0RE_1RE1LG_1RF0RC_1LB1LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_06 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1RE_0RE1LC_1LG1RF_0LC1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1LE_0LE1RC_1RG1LF_0RC1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_07 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD---_0RG1RE_1LF1RD_0LG1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD---_0LG1LE_1RF1LD_0RG1RG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LD0RF_1LC1LE_1RG0LA_1RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RD0LF_1RC1RE_1LG0RA_1LA0LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_1LD0LE_1RA0LA_0LC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_1RD0RE_1LA0RA_0RC1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_1LD0LE_1RA0LA_0LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_1RD0RE_1LA0RA_0RD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_1LD0LE_1RA0LA_0RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_1RD0RE_1LA0RA_0LB1LG_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD0RF_1LD0LE_1RA0LA_0RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD0LF_1RD0RE_1LA0RA_0LE1LG_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_13 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RF_1RA0LA_1LE0LD_---1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LF_1LA0RA_1RE0RD_---1LG_0LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0LC_0LA0RD_1RG0RF_1LF1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0RC_0RA0LD_1LG0LF_1RF1LC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_15 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD---_0LE1LE_0RA0LF_1LD1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD---_0RE1RE_0LA0RF_1RD1LG_0LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_16 : ~halts (TM_from_str "1RB1LA_1RC1LD_0RD0RG_1LE0LA_1RF1LE_---1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_0LD0LG_1RE0RA_1LF1RE_---1LG_1RD0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_17 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RE_1RC0LA_1LD0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LE_1LC0RA_1RD0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_123_18 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_0RG0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_0LG0RB_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_123_19 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RB_1LE0RF_0RD0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LB_1RE0LF_0LD0RA_1LG1RF_---1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_20 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RD_1LE0RF_1LF0LA_0RG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LD_1RE0LF_1RF0RA_0LG1RF_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_21 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RD_1LE0RF_1LF0LA_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LD_1RE0LF_1RF0RA_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_123_22 : ~halts (TM_from_str "1RB1LA_1RC1LF_0LD0RE_---1RE_1LF0RG_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0RD0LE_---1LE_1RF0LG_1RG0RA_1LD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_123_23 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RE_1LE0RB_0RG0LA_0LB1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0LE_1RE0LB_0LG0RA_0RB1RE_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_123_24 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD0RB_1LG0RE_1RF1LE_---1RD_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD0LB_1RG0LE_1LF1RE_---1LD_0LD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
