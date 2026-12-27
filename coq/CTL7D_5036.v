(* CTL7D_5036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5036) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_00 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5036_01 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RE_1RB0LC_0RF1RA_---1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LE_1LB0RC_0LF1LA_---1LC_0RB1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_02 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_0LF1LE_---1LD_1RD0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_0RF1RE_---1RD_1LD0RG_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5036_03 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0LF0LC_1RC1LC_1LA---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0RF0RC_1LC1RC_1RA---_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_04 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RC_1LF1LE_1LA0LD_1RE---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LC_1RF1RE_1RA0RD_1LE---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1LG1LE_1RA1LF_1RG1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD---_1RG1RE_1LA1RF_1LG1RD_1LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5036_06 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LA_---0LE_0LC0LF_1LG1RC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RA_---0RE_0RC0RF_1RG1LC_1LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_07 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LF_---0LE_1RA1LF_1LE0LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RF_---0RE_1LA1RF_1RE0RC_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5036_08 : ~halts (TM_from_str "1RB1LA_0LA0LC_1LD1LC_0RE1RG_1RF1RE_0RB0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_1RD1RC_0LE1LG_1LF1LE_0LB0LD_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE0LG_0LF0LA_1RC0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LB_0LA1RD_1RE0RG_0RF0RA_1LC0RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_10 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RG0LD_1RE0LC_1LF0RA_1RC1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1LG0RD_1LE0RC_1RF0LA_1LC1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_11 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0LD_1RE0LB_0LA0RF_1RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0RD_1LE0RB_0RA0LF_1LD0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5036_12 : ~halts (TM_from_str "1RB1LA_0RC0LD_1RD0RG_0RE0LB_1LF0RA_1RA---_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1LD0LG_0LE0RB_1RF0LA_1LA---_1LF1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_13 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LB1RC_1RA1LF_1LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RB1LC_1LA1RF_1RD1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_14 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RF_1LB1RB_0LA1LD_0RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LF_1RB1LB_0RA1RD_0LB1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_15 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_0LE1RG_1LA1LE_0RC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_0RE1LG_1RA1RE_0LC1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_16 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD0LA_1LE0RE_1RF1LE_---1RC_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD0RA_1RE0LE_1LF1RE_---1LC_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5036_17 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD1RG_1LE0LA_---1LF_1LB0RC_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_0RD1LG_1RE0RA_---1RF_1RB0LC_0LC1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_18 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE0RG_0LF0LA_---0LB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE0LG_0RF0RA_---0RB_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_19 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE1RF_0LF0LA_0LG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE1LF_0RF0RA_0RG0RB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_20 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD0LA_1RE1RG_0LF0LA_---0LB_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD0RA_1LE1LG_0RF0RA_---0RB_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_21 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD1RG_1RE1LB_1LA0RA_---0LA_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD1LG_1LE1RB_1RA0LA_---0RA_0LF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_22 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_1LE0LA_0LA1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_1RE0RA_0RA1RE_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_23 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_1LE1LD_0LA1LE_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_1RE1RD_0RA1RE_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5036_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LD0LF_0RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RD0RF_0LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
