(* CTL7D_5122.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5122) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA1LD_0RA0LE_0LF0LA_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA1RD_0LA0RE_0RF0RA_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_01 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LE0LD_1RA1LF_1LD0LE_---1LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RE0RD_1LA1RF_1RD0RE_---1RG_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1RF_0LG0LE_1LB0LF_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1LF_0RG0RE_1RB0RF_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1RF_1RB0LE_1LB0LF_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1LF_1LB0RE_1RB0RF_1LG0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_04 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0RG_0LE1LD_0LF1LD_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0LG_0RE1RD_0RF1RD_1LA1LB_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_05 : ~halts (TM_from_str "1RB1RB_1LC0RD_0LF1LA_1RG1RE_1LF0RF_1RB1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0RF1RA_1LG1LE_1RF0LF_1LB1RC_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5122_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_0LE1LC_1RA0LE_---1RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_0RE1RC_1LA0RE_---1LG_0LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_07 : ~halts (TM_from_str "1RB1RB_1LC1RG_1LF1LD_0RE0LC_0RA1LB_0RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1RF1RD_0LE0RC_0LA1RB_0LA0RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_08 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RB_0RA1LE_1LA1LF_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD1LB_0LA1RE_1RA1RF_---1RG_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_09 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RA_0LE0LE_1LE1LF_1LA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD1LA_0RE0RE_1RE1RF_1RA0RA_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_10 : ~halts (TM_from_str "1RB1RC_1LA0LA_0RC0RD_1LE1LA_0LE1LF_0LG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_0LC0LD_1RE1RA_0RE1RF_0RG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_11 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LD0RB_0RE0LB_1RC1RF_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1RD0LB_0LE0RB_1LC1LF_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_12 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1RA0RE_1RF0LB_0RG0LD_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1LA1RC_1LA0LE_1LF0RB_0LG0RD_1RB0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_13 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RG0LD_1RE1LE_0LF0RC_1RA1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_1LG0RD_1LE1RE_0RF0LC_1LA1RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_14 : ~halts (TM_from_str "1RB1RD_0RC1RB_0LD0RB_1LD0LE_1LA0LF_1LG0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_0RD0LB_1RD0RE_1RA0RF_1RG0RB_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_15 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RC0LD_1RA0LE_0LG0LF_---1RC_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0LC0RD_1LA0RE_0RG0RF_---1LC_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_16 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LA1LA_1LE0LB_1LB0LF_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RA1RA_1RE0RB_1RB0RF_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_17 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_0RE1RG_1RF0LF_1LB---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RD_0LE1LG_1LF0RF_1RB---_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_18 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF0LD_1LA1LG_0RC1RF_1RD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LF0RD_1RA1RG_0LC1LF_1LD1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_19 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA1LB_1RG1RE_---0LF_1LD1LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA1RB_1LG1LE_---0RF_1RD1RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_20 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA0LB_1RE0RF_---1LA_1LB1RA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA0RB_1LE0LF_---1RA_1RB1LA_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0RA_0RA1RF_0RG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0LA_0LA1LF_0LG0RA_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5122_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0RA_1LA1RF_0RG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0LA_1RA1LF_0LG0RA_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_23 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RA_0LF1LE_1LD0LE_1LG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RA1LA_0RF1RE_1RD0RE_1RG0LB_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5122_24 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA1LE_1LC---_0LD0LB_1LA0LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_0RA1RE_1RC---_0RD0RB_1RA0RG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
