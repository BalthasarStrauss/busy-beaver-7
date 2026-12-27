(* CTL7D_4677.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4677) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LB1RD_1LC0RD_1RF1RG_1LG0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RB1LD_1RC0LD_1LF1LG_1RG0LA_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_01 : ~halts (TM_from_str "1RB---_0LC1LF_1LA0LD_1LE1RF_0RB0LB_1RG0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1RA0RD_1RE1LF_0LB0RB_1LG0LG_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_02 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC0RF_0LG1LF_1LD0LB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC0LF_0RG1RF_1RD0RB_0RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_03 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RB_1RE1LF_1LE1RC_0RE1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LB_1LE1RF_1RE1LC_0LE1RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RG_1LB0LF_1LA0RF_0LB0LD_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LG_1RB0RF_1RA0LF_0RB0RD_1LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_05 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LD_1LE0RG_1LA1LF_1LC1RG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0RD_1RE0LG_1RA1RF_1RC1LG_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_06 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_0LE0RE_1RF1LC_0RB1RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_0RE0LE_1LF1RC_0LB1LA_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_07 : ~halts (TM_from_str "1RB---_1LC0LE_0LE1LD_0LE1LB_1RF0LB_0RG1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RE1RD_0RE1RB_1LF0RB_0LG1LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_08 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RB_0LC0LE_1RF1RG_1LG0RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RD1LB_0RC0RE_1LF1LG_1RG0LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1LF1LE_0RC0LD_1LA0LB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1RF1RE_0LC0RD_1RA0RB_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE0RG_0LC0LB_0RD1RB_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE0LG_0RC0RB_0LD1LB_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_1RA1LE_0RC0LB_1RG0LD_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LF_1LA1RE_0LC0RB_1LG0RD_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_12 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RA_0RF0LE_0RD1LB_1RG0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LA_0LF0RE_0LD1RB_1LG0RF_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RB_1RB1LE_0LA0LF_1LG1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LB_1LB1RE_0RA0RF_1RG1RF_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_14 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RB_1LE0RF_1LB0LB_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LB_1RE0LF_1RB0RB_0LA1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_15 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_1RE0LD_1RE0RF_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_1LE0RD_1LE0LF_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_16 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB---_1LD1LE_0LE0LF_1RG0LB_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB---_1RD1RE_0RE0RF_1LG0RB_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4677_17 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RB_0RB0LE_1LD0LF_1LG1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LB_0LB0RE_1RD0RF_1RG1RC_1RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4677_18 : ~halts (TM_from_str "1RB0LD_0LC1LE_---0RD_1LA0LB_1LA0RF_1RE1RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RE_---0LD_1RA0RB_1RA0LF_1LE1LG_1LF0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_19 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0LE0LG_0LG1LF_1LE---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0RE0RG_0RG1RF_1RE---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_20 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_0LE0LG_0LG1LF_1LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_0RE0RG_0RG1RF_1RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_0RG0LF_1LD---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_0LG0RF_1RD---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_22 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_0RG1LF_0RB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_0LG1RF_0LB---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4677_23 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA1LF_1RG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA1RF_1LG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4677_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LA0LA_1RB0RF_0LD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RA0RA_1LB0LF_0RD0RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
