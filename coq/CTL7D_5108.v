(* CTL7D_5108.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5108) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_0LG0LF_0LB0RE_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_0RG0RF_0RB0LE_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RD_1RB0LE_1LG0LF_0LB1LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LD_1LB0RE_1RG0RF_0RB1RD_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RE_1RC1LC_1RB0LF_1LD0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LE_1LC1RC_1LB0RF_1RD0RG_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0LF0LE_1RD1LD_1RB0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0RF0RE_1LD1RD_1LB0RF_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_0LG1LD_1RB0RE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_0RG1RD_1LB0LE_1LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RF_0LF0LE_0LG1LD_1RB0LA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LF_0RF0RE_0RG1RD_1LB0RA_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_06 : ~halts (TM_from_str "1RB---_1RC1LE_1RD0RG_0LB0RG_0LE1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD0LG_0RB0LG_0RE1RF_0RA0RF_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_07 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RE_0RA0LE_1LA0LD_0LE1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LE_0LA0RE_1RA0RD_0RE1RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5108_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RF0LE_1RA0LC_0RB1LF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LF0RE_1LA0RC_0LB1RF_1LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5108_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RG_0LD0LE_1LA1LF_0LA0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LG_0RD0RE_1RA1RF_0RA0RF_0LG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_10 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RD1RC_1LE1RG_0LA0LF_0LA1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LA_1LD1LC_1RE1LG_0RA0RF_0RA1RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_11 : ~halts (TM_from_str "1RB0LA_0LC0RE_0RF0LD_1LA0LB_0RB1RA_1RG---_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_0LF0RD_1RA0RB_0LB1LA_1LG---_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_12 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RD_0LE---_1LA1LF_1RC0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LD_0RE---_1RA1RF_1LC0RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5108_13 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RA_---1LE_1RC1LF_0LG1LA_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA0LA_---1RE_1LC1RF_0RG1RA_0RB1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5108_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1RD0RA_1LE1LA_0LB0LF_1LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1LD0LA_1RE1RA_0RB0RF_1RG1RD_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_15 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RD1LD_0LE0RB_1LB---_1RG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LD1RD_0RE0LB_1RB---_1LG1RA_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5108_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1RF0RE_0RG0LC_1LA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_1LF0LE_0LG0RC_1RA0LD_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5108_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA1LD_1RG0RF_0RC0LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA1RD_1LG0LF_0LC0RG_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_18 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF0LD_1RA---_1LF0RB_0LG0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF0RD_1LA---_1RF0LB_0RG0LG_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_19 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE1LD_1RE---_0LG1RB_1LE0RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE1RD_1LE---_0RG1LB_1RE0LB_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_20 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LF0LD_1RE---_0RF0RG_1LF1LA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RF0RD_1LE---_0LF0LG_1RF1RA_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_21 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LB1LD_1RE0RG_0LC1RF_---1RA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RB1RD_1LE0LG_0RC1LF_---1LA_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_22 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RA1LD_1RE1LF_---0RC_1RD0LB_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LA1RD_1LE1RF_---0LC_1LD0RB_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5108_23 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RE_0LD1LA_1RF1LE_0RF0RG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LE_0RD1RA_1LF1RE_0LF0LG_0LC1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5108_24 : ~halts (TM_from_str "1RB0LA_1RC0LF_1LD0RF_0LA0LE_0LA1LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1RD0LF_0RA0RE_0RA1RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
