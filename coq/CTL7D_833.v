(* CTL7D_833.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 833) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1RE---_0LC0RA_0LF1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1LE---_0RC0LA_0RF1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_01 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1RE---_0LC0RA_0LF1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1LE---_0RC0LA_0RF1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_02 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1RE---_0LC0RA_1LE1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1LE---_0RC0LA_1RE1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_03 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1RE---_0LC0RA_1LE1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1LE---_0RC0LA_1RE1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1RE---_0LC0RA_1RE1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1LE---_0RC0LA_1LE1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0LF_1RE---_0LC0RA_1RE1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0RF_1LE---_0RC0LA_1LE1RG_1LA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD0RF_1RE---_0LC0RA_0LF1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD0LF_1LE---_0RC0LA_0RF1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_833_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD1LF_0LE0RB_1LC0LE_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD1RF_0RE0LB_1RC0RE_1LG1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_833_08 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD1LF_1LB0RB_1LC0LE_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_1LD1RF_1RB0LB_1RC0RE_1LG1RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_09 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD---_0RE0LA_1LE0RA_1RD0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD---_0LE0RA_1RE0LA_1LD0RG_0LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_10 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD0LE_1RE0LE_1LD0LA_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD0RE_1LE0RE_1RD0RA_1LG0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_833_11 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1LC_1RE0LE_1LD0LA_1RG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD1RC_1LE0RE_1RD0RA_1LG0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_12 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1RG_0RE0LF_1LE1RA_0LA1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD1LG_0LE0RF_1RE1LA_0RA1RD_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_13 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD---_0LE0LG_0RA0LF_1LG1RE_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD---_0RE0RG_0LA0RF_1RG1LE_1LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_14 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD---_0LE0RE_1LF1LE_0RA0RG_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD---_0RE0LE_1RF1RE_0LA0LG_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_15 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD1LC_1LE0RC_0RB0LE_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD1RC_1RE0LC_0LB0RE_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_16 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD1RA_0LE---_0LF0LE_0RG0RC_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD1LA_0RE---_0RF0RE_0LG0LC_1LG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_17 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LD_0RE1LG_1LF1RD_1RA1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RD_0LE1RG_1RF1LD_1LA1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_18 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LE_1LE1RA_1LC0LE_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RE_1RE1LA_1RC0RE_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_19 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LF_0RE---_1LA1LG_0LE1RB_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RF_0LE---_1RA1RG_0RE1LB_0LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_20 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LF_0RE---_1LA1LG_0LE1RB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RF_0LE---_1RA1RG_0RE1LB_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_21 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0LF_0RE0RB_1LA0LA_0LG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD0RF_0LE0LB_1RA0RA_0RG1LB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_22 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_0LE0LD_1LB1LE_---1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1LD1LG_0RE0RD_1RB1RE_---1RD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_23 : ~halts (TM_from_str "1RB1LA_0RC1RG_1LD---_1LE0LE_0RF1LF_1RA0LD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1RD---_1RE0RE_0LF1RF_1LA0RD_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_833_24 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_0RE---_1RF1LA_1LF0LC_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD0RE_0LE---_1LF1RA_1RF0RC_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
