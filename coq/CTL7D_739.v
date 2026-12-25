(* CTL7D_739.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 739) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_0LB0LC_1RF0RG_---0LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_0RB0RC_1LF0LG_---0RG_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LF0RF_0LG0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RF0LF_0RG0LC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0RG_0LD0RF_---0RC_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0LG_0RD0LF_---0LC_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LD_1RB0LF_1RF1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RD_1LB0RF_1LF1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0LE1LG_1RF0LE_1RA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_0RE1RG_1LF0RE_1LA0LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_739_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_1LE1LC_1RA0LC_1LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RF0RD_1RE1RC_1LA0RC_1RA0RE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_06 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1RE0RC_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_1LE0LC_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RA_0LE0RG_0LC1RF_1LG---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD0LA_0RE0LG_0RC1LF_1RG---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_08 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD1RE_0RA1RA_1LB1RG_1RD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD1LE_0LA1LA_1RB1LG_1LD0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_739_09 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1LC_1RA0LC_1RB1RF_0LA1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1RC_1LA0RC_1LB1LF_0RA1LG_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_10 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD0RA_1LA1LC_0RB---_1RG1LF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0RD0LA_1RA1RC_0LB---_1LG1RF_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_11 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD---_0RF0LE_0LD0LB_1RG1LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD---_0LF0RE_0RD0RB_1LG1RG_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_12 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RF_1LE0LG_1LF0LD_1RA1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LF_1RE0RG_1RF0RD_1LA1RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_13 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1RA0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1LA0RE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_14 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RD1LD_0LE1LE_1LC1RA_0RG1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1LD1RD_0RE1RE_1RC1LA_0LG1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_15 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LA_1LE0RF_0LA0LD_1LD1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RA_1RE0LF_0RA0RD_1RD1LG_1LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_16 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_1RE1LA_1LF0LG_0LC1LF_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_1LE1RA_1RF0RG_0RC1RF_0RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_17 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LC_1LE1RA_1LC1LE_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD0RC_1RE1LA_1RC1RE_1LG0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_18 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD1RF_1RE1LG_1LC0LA_0LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD1LF_1LE1RG_1RC0RA_0RB1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_19 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE1RB_0LA0LE_1RG---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RD_1RE1LB_0RA0RE_1LG---_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_20 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_739_21 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1RF_1LE0RC_1RB0LE_1RA0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_0RD1LF_1RE0LC_1LB0RE_1LA0RF_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_22 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LC1RD_1LF0LE_1LD1RB_1RA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RC1LD_1RF0RE_1RD1LB_1LA0RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_739_23 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC1RD_1RA1LE_1LB0LE_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC1LD_1LA1RE_1RB0RE_1LA0LG_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_739_24 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE0LG_1LF0LA_1RD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE0RG_1RF0RA_1LD1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
