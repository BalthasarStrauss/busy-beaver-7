(* CTL7D_2453.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2453) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LD_1RA0LF_0RC1RG_1RD0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RD_1LA0RF_0LC1LG_1LD0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA---_1RA1LF_0LE0LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD1RB_1LA---_1LA1RF_0RE0RG_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_0RF1RG_0LC0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_0LF1LG_0RC0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG1LD_1RE0LC_---0LA_0LC0RD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG1RD_1LE0RC_---0RA_0RC0LD_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG1LD_1RE0LC_---1RB_0LA0RD_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG1RD_1LE0RC_---1LB_0RA0LD_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_05 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LD0RC_0LE0LF_1RA1LE_0RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RD0LC_0RE0RF_1LA1RE_0LA1RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_06 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_1LE0LE_1RF0LD_0RA0RD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LG_1RE0RE_1LF0RD_0LA0LD_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_07 : ~halts (TM_from_str "1RB1RA_1RC0LA_1RD0LF_1RE0RC_1LF1RG_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RA_1LD0RF_1LE0LC_1RF1LG_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_08 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE1RG_1LC1LF_---1LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE1LG_1RC1RF_---1RE_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_09 : ~halts (TM_from_str "1RB1RA_1RC0RE_0RD0LF_1LE0RB_1LC1RE_0LG1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0LD0RF_1RE0LB_1RC1LE_0RG1RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_10 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD0RE_1LB0LD_0RF1RG_0LA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD0LE_1RB0RD_0LF1LG_0RA0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_11 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD0RB_1LE0LG_1LF1LE_1RC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD0LB_1RE0RG_1RF1RE_1LC0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2453_12 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD1LD_1LE0LC_1LF1LD_1LA---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LG_1RD1RD_1RE0RC_1RF1RD_1RA---_0LB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_13 : ~halts (TM_from_str "1RB1RB_1LA0LC_1RG1LD_0LE1LB_0RF0LE_1LC1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA0RC_1LG1RD_0RE1RB_0LF0RE_1RC1LF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_14 : ~halts (TM_from_str "1RB1RB_1LC0LE_---0LD_1RE1RB_1LF0RF_1RA1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_---0RD_1LE1LB_1RF0LF_1LA1RG_1LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_15 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE1LD_0RF0LB_0LG1RF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE1RD_0LF0RB_0RG1LF_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_16 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE1LD_1RF0LB_0RA0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE1RD_1LF0RB_0LA0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2453_17 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_1RC1LG_---0LB_1RA0RD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1LE0RD_1LC1RG_---0RB_1LA0LD_0RD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_18 : ~halts (TM_from_str "1RB1RB_1LC1LG_1LD0LC_0RE0RC_---0RF_1RG1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RG_1RD0RC_0LE0LC_---0LF_1LG1LE_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2453_19 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LG_1LA1LB_1LC0RA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RG_1RA1RB_1RC0LA_1LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_20 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA0LA_0LC1LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA0RA_0RC1RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_21 : ~halts (TM_from_str "1RB1RB_1RC1RD_1RD---_1LE0RA_1RD0LF_1LG0LE_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1LD---_1RE0LA_1LD0RF_1RG0RE_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_22 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2453_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1RG0LE_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1LG0RE_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2453_24 : ~halts (TM_from_str "1RB1RC_0LC0RD_1LD0LB_1RE1LC_1LF1RF_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_1RD0RB_1LE1RC_1RF1LF_1LG1LA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
