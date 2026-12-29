(* CTL7D_6803.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6803) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0RB0LE_1RC1LC_0RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_0LB0RE_1LC1RC_0LA0LG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_01 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0RE0LE_1RC1LC_0RA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_0LE0RE_1LC1RC_0LA0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6803_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LB_1LB1LE_1LF1LG_0RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RB_1RB1RE_1RF1RG_0LA1LA_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6803_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LF_1LB1LE_0LD1LC_---1RD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RF_1RB1RE_0RD1RC_---1LD_0LA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_04 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD1RE_0RB1LD_0RG1LF_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD1LE_0LB1RD_0LG1RF_1RE1LB_---0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_05 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RA_1LA0RE_1RD1RG_0RD0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LA_1RA0LE_1LD1LG_0LD0RA_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_06 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LC1LE_0RA0RE_0LG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RC1RE_0LA0LE_0RG1LF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD---_1LE1LF_1RA0RG_1RE1LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD---_1RE1RF_1LA0LG_1LE1RD_0LF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0LE_1LF1RE_1RG1LC_1LA---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0RE_1RF1LE_1LG1RC_1RA---_0LG1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RF_1RB1LE_0LC1LC_0LA1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LF_1LB1RE_0RC1RC_0RA1LG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_10 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RF_1LE1LA_1LF0RC_0RC0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RD1LF_1RE1RA_1RF0LC_0LC0RG_---1LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_11 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD1RG_1LE1LA_0LF0RC_1RD---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RD1LG_1RE1RA_0RF0LC_1LD---_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6803_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_0RD0RG_0RE0LA_1LF1LC_1LE1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_0LD0LG_0LE0RA_1RF1RC_1RE1RD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6803_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LA1LD_0RB1RC_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LF_1RA1RD_0LB1LC_0LG1LE_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1LB_0LE0LA_0LB1LE_1RG0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1RB_0RE0RA_0RB1RE_1LG0LF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6803_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_1RG1LE_0LF1RF_0RG1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA---_1LG1RE_0RF1LF_0LG1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_16 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1LE1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1RE1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6803_17 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_18 : ~halts (TM_from_str "1RB0LE_0LC1RD_1RA0LB_1LA0LG_1RF1LC_0RF0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1LA0RB_1RA0RG_1LF1RC_0LF0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_19 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RE_1RA1LF_1LG1RC_0LE1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LE_1LA1RF_1RG1LC_0RE1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_20 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_0LD1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_0RD1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_21 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_0RA1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_0LA1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_22 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_0RD1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_0LD1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_23 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LA1LG_1LB1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RA1RG_1RB1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6803_24 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD1RD_1RE0RB_1RF1RE_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD1LD_1LE0LB_1LF1LE_1RG1RB_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
