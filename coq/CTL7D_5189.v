(* CTL7D_5189.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5189) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LA0RD_0LB0RE_0LF1RD_1LG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RA0LD_0RB0LE_0RF1LD_1RG---_1RD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_01 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE1LG_0RC0LF_1LD0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD1LB_1RE1RG_0LC0RF_1RD0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_02 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD1RD_1RG1RE_---0LF_1LD1LB_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD1LD_1LG1LE_---0RF_1RD1RB_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_03 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0RA_0LE1RC_---1LF_0LG1LC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0LA_0RE1LC_---1RF_0RG1RC_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_04 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RF_1LB0RG_---0LA_0LB1LF_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LF_1RB0LG_---0RA_0RB1RF_1LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5189_05 : ~halts (TM_from_str "1RB1LG_0LC1LD_0RE1LA_---1RE_0LF0RE_1RA0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_0LE1RA_---1LE_0RF0LE_1LA0RG_1RB0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_06 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD1RE_1LE0RC_---0LF_1LC1LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD1LE_1RE0LC_---0RF_1RC1RA_0LG1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_07 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LF0LD_1RE0RE_1LB---_1RA1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1RF0RD_1LE0LE_1RB---_1LA1LG_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_08 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LF0LD_1RE1RF_1LB---_1RA1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1RF0RD_1LE1LF_1RB---_1LA1LG_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD1LB_1RB0LG_0RB1RF_0RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD1RB_1LB0RG_0LB1LF_0LA0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LA0LD_0LE---_0LF0RB_1LB0RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RA0RD_0RE---_0RF0LB_1RB0LA_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_11 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LG1LD_1LE0LA_0LF0LG_0RG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RG1RD_1RE0RA_0RF0RG_0LG---_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_12 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LF1LD_1LE0LC_1RA0RA_0LD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RF1RD_1RE0RC_1LA0LA_0RD1RG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_13 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD0RC_0LE1LB_1RF0RG_1RA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RD0LC_0RE1RB_1LF0LG_1LA---_1RC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_14 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_1LE1LF_1RA0LG_0LC0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LB1RD_1RE1RF_1LA0RG_0RC0RC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_15 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_1LE1LF_1RA0LG_0LC0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LB1RD_1RE1RF_1LA0RG_0RC0LD_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF1LD_0RA0LE_0LF0LA_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF1RD_0LA0RE_0RF0RA_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_17 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LD0RD_---0LE_1LF1LG_1LG0LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RD0LD_---0RE_1RF1RG_1RG0RE_0LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_18 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD1RD_1RF0LE_1LB0LD_0RA---_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD1LD_1LF0RE_1RB0RD_0LA---_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_19 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0LE_1LF1LC_0LD1LE_0LG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0RE_1RF1RC_0RD1RE_0RG0LA_1LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_20 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LD1LG_1LF0LE_1LC1LD_1RA0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_0RD1RG_1RF0RE_1RC1RD_1LA0LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_21 : ~halts (TM_from_str "1RB1RB_1RC1LC_0LD0LB_1RE0LD_1RF0RD_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RC_0RD0RB_1LE0RD_1LF0LD_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_22 : ~halts (TM_from_str "1RB1RC_0LA1RG_1LD---_0LE0LD_1RF0LB_1RF0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LG_1RD---_0RE0RD_1LF0RB_1LF0LA_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5189_23 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD1RA_0LE0LD_1RF0RG_1RE---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD1LA_0RE0RD_1LF0LG_1LE---_1RG0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5189_24 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1RA_0LF0LE_0RE1LD_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1LA_0RF0RE_0LE1RD_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
