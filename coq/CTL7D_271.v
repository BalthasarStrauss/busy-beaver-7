(* CTL7D_271.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 271) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_271_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RC_1RG0LE_1LA1LA_1LG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LC_1LG0RE_1RA1RA_1RG---_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_271_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RF_1RG0LE_1LA1LA_1LD---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LF_1LG0RE_1RA1RA_1RD---_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LA_---1LE_1LF1LE_1RA0LG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RA_---1RE_1RF1RE_1LA0RG_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LA_---1RE_1LF1LE_1RA0LG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RA_---1LE_1RF1RE_1LA0RG_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1LG_0LB0LE_0RC1LA_1RA0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1RG_0RB0RE_0LC1RA_1LA0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1LE0LD_1LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_1RE0RD_1RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1LF1LE_0LD0RA_1RE0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_1RF1RE_0RD0LA_1LE0RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_0LE---_1LF1LE_1RA0LG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1RA_0RE---_1RF1RE_1LA0RG_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD1LA_---1RE_1LF0RE_1LG1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0RD1RA_---1LE_1RF0LE_1RG1RF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_271_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0LF_0LE---_1LA1LB_1LE1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD0RF_0RE---_1RA1RB_1RE1RE_0LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD1LA_0LE---_1LF0RE_1LG1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD1RA_0RE---_1RF0LE_1RG1RF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA1LD_1RC1RE_---0RF_1LC1RD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA1RD_1LC1LE_---0LF_1RC1LD_1LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD---_0LE1LD_0LF1LG_1RG1LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD---_0RE1RD_0RF1RG_1LG1RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0LD_1LF1RE_---1LA_1LA0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0RD_1RF1LE_---1RA_1RA0LA_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_15 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1LF0RC_0RD0RA_0LA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1LE_1RF0LC_0LD0LA_0RA0RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_16 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LF_0RE1LA_1LC1RA_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RF_0LE1RA_1RC1LA_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_17 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LF_0RE1LA_1LC1RG_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RF_0LE1RA_1RC1LG_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_18 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0RF_1RE1LA_---0RA_1RE1RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1RD0LF_1LE1RA_---0LA_1LE1LG_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_271_19 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LA1RD_1LE0RF_0RG0LB_1RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1RA1LD_1RE0LF_0LG0RB_1LG---_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_20 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD1RE_0LB0LA_0RF0RC_1LF1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD1LE_0RB0RA_0LF0LC_1RF1LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_21 : ~halts (TM_from_str "1RB0LC_1RC1LC_1RD0LF_1RE0RA_1LB1RG_1RC1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1LD0RF_1LE0LA_1RB1LG_1LC1RA_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_22 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LB0LA_1LA1RE_0RF0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0RB0RA_1RA1LE_0LF0RE_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_271_23 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LB1LA_1LA1RE_0RF0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0RB1RA_1RA1LE_0LF0RE_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_271_24 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LD0RE_0LA1LB_1RF1RA_0RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0RD0LE_0RA1RB_1LF1LA_0LA0LG_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
