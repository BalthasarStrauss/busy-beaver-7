(* CTL7D_521.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 521) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_00 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD1LE_1RF0LC_0LA1LD_0RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD1RE_1LF0RC_0RA1RD_0LG0LD_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_01 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD1LE_1RF0LC_0LA1LD_1RG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD1RE_1LF0RC_0RA1RD_1LG0LD_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_02 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0LG_1LE1LD_0RF0LC_0LA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LC_1RD0RG_1RE1RD_0LF0RC_0RA1LF_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_03 : ~halts (TM_from_str "1RB0RA_1RC1RD_0LB0LE_1LE1RA_---1LF_1LA1LG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_0RB0RE_1RE1LA_---1RF_1RA1RG_0RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_04 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB1RG_0LC0LE_1LF1LD_1LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RB1LG_0RC0RE_1RF1RD_1RD1RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_521_05 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD1RG_0LE1LF_1RA1LF_1LD0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1LD1LG_0RE1RF_1LA1RF_1RD0RD_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LE_0LA0LC_1LC0LB_0RG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD0RE_0RA0RC_1RC0RB_0LG---_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LE_0LA0LC_1LC0LB_0RG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD0RE_0RA0RC_1RC0RB_0LG---_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0RG_1RF1LE_1LF0LE_1RA0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD0LG_1LF1RE_1RF0RE_1LA0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_521_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD0RG_1LE0LD_1RF1LD_---0RB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1LD0LG_1RE0RD_1LF1RD_---0LB_1RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_521_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_0LD1RD_1LE1LF_1RC0RE_0LB0LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LD_1RA0LE_1RE1LF_1RF0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0RD_1LA0RE_1LE1RF_1LF0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_521_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0RF_1LE0LD_1LF1LD_0RB0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD0LF_1RE0RD_1RF1RD_0LB0RA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_13 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD---_1LE0RG_1RA0LF_1RB0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD---_1RE0LG_1LA0RF_1LB0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_14 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD---_1LE1RG_1RA0LF_1RC0LE_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD---_1RE1LG_1LA0RF_1LC0RE_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_15 : ~halts (TM_from_str "1RB0RB_0LC0LB_1LD1LC_0RE0LB_1RF1RE_1RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_1RD1RC_0LE0RB_1LF1LE_1LG0LB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_16 : ~halts (TM_from_str "1RB0RB_0LC0LB_1LD1LC_0RE0LB_1RF1RE_1RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_1RD1RC_0LE0RB_1LF1LE_1LG0LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_17 : ~halts (TM_from_str "1RB0RB_0LC0LB_1LD1LC_0RE0LB_1RF1RE_1RG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RB_1RD1RC_0LE0RB_1LF1LE_1LG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_18 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE0LD_1LC1RD_0RG1RA_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE0RD_1RC1LD_0LG1LA_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_19 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LD1LC_0RE1LB_0RA1RE_1LB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_1RD1RC_0LE1RB_0LA1LE_1RB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_20 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LD1LC_0RE1LB_0RA1RE_1LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_1RD1RC_0LE1RB_0LA1LE_1RB1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_21 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LG0LD_0RE1RD_1RF---_1RC1RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_1RG0RD_0LE1LD_1LF---_1LC1LG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_22 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RD1LB_0LE0RF_1LC1LD_1RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LC_1LD1RB_0RE0LF_1RC1RD_1LG1LE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_521_23 : ~halts (TM_from_str "1RB0RB_0LC0RE_0LD1LC_0LE1LE_1RF1LC_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_0RD1RC_0RE1RE_1LF1RC_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_521_24 : ~halts (TM_from_str "1RB0RB_0LC0RE_0LD1RC_1LE1LD_1RA1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_0RD1LC_1RE1RD_1LA1RF_0RB1RG_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
