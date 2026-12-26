(* CTL7D_2254.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2254) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_0LG1LE_1LF0RG_0LB---_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_0RG1RE_1RF0LG_0RB---_0LC1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RF_0LA0LC_1RB0LD_0LF0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LF_0RA0RC_1LB0RD_0RF0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF0RG_---1LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_0RC0RA_0LF0LG_---1RA_1RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1RE0LD_1LA0RA_---1LG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LF_1LE0RD_1RA0LA_---1RG_1RC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LE_0LE0LA_0RA1LC_0RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1RE_0RE0RA_0LA1RC_0LD1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2254_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1RA_0LE0RC_---1LF_1LG0LF_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1LA_0RE0LC_---1RF_1RG0RF_0RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2254_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RE_1LB1LD_0LF1RE_---0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LE_1RB1RD_0RF1LE_---0RB_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LC1LA_1RE0LF_---0RD_1RA1LF_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RC1RA_1LE0RF_---0LD_1LA1RF_0LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0LC_1LE0RE_1LF1LF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD0RC_1RE0LE_1RF1RF_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LD_0LF0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RD_0RF0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2254_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_0LC1LB_1LA0RC_0LG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA1LE_0RC1RB_1RA0LC_0RG0LA_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_11 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA0RF_---0LE_1LA1LA_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RA0LF_---0RE_1RA1RA_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2254_12 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD0RD_0RG1LE_1RF1LF_0LA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RD0LD_0LG1RE_1LF1RF_0RA0RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_13 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_0LF1LE_1RB0LA_1LB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_0RF1RE_1LB0RA_1RB0RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2254_14 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LB0RE_1LF0LA_1RD1RG_0RD1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RB0LE_1RF0RA_1LD1LG_0LD1RC_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2254_15 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD0RF_0LA0LE_0LG1LC_1RC1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD0LF_0RA0RE_0RG1RC_1LC1LF_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2254_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD0RA_0RE0LD_1LF1RG_1LA---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1LD0LA_0LE0RD_1RF1LG_1RA---_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RE_1LE1LC_1RF0LA_---0RB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LE_1RE1RC_1LF0RA_---0LB_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_18 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD1RE_1RE0LA_1LA0RF_1RA1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RD1LE_1LE0RA_1RA0LF_1LA1LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_19 : ~halts (TM_from_str "1RB1LE_0LC---_1RG1RD_1RE0RA_1LF0LC_0LG0LF_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LG1LD_1LE0LA_1RF0RC_0RG0RF_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_20 : ~halts (TM_from_str "1RB1LE_0LC0LD_1RF1RD_1LA0LE_1LB1RG_1RG---_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RD_1LF1LD_1RA0RE_1RB1LG_1LG---_0LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_21 : ~halts (TM_from_str "1RB1LE_0LC0RC_1RD0RD_1LA1RF_0LA0RG_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1LD0LD_1RA1LF_0RA0LG_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_22 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LA_0LA1RG_1RF0LB_1RG0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RA_0RA1LG_1LF0RB_1LG0RF_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_23 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1LD_1RA0LF_1RB0LD_1LD0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1RD_1LA0RF_1LB0RD_1RD0RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2254_24 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0RD_1LE0LF_0LF0LD_1LA1LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0LD_1RE0RF_0RF0RD_1RA1RB_0LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
