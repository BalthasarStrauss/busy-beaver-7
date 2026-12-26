(* CTL7D_1203.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1203) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_00 : ~halts (TM_from_str "1RB0LC_1LC0LG_1RD1RC_1LE1RF_0LB0LE_1LA0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1LD1LC_1RE1LF_0RB0RE_1RA0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1203_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LF1LD_1RE1LG_1LB1RE_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1RF1RD_1LE1RG_1RB1LE_1RG---_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1RD0LB_1LB1RF_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB1RD_1LD0RB_1RB1LF_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_1RE0LC_1LA1LE_0RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0RD_1LE0RC_1RA1RE_0LG0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC0RC_1RG0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC0LC_1LG0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC1LC_0RA0RC_1RG1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC1RC_0LA0LC_1LG1LB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_06 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RD1LB_0RF1RE_---0RA_1RA1LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_0LD1RB_0LF1LE_---0LA_1LA1RG_1LE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE1LD_---1RF_0LB0RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1LE1RD_---1LF_0RB0LG_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1203_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_1LD1RE_0RF0RB_0RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_1RD1LE_0LF0LB_0LG1LB_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_09 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RE1LA_0RG0RC_0RF1RE_1LF0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LE1RA_0LG0LC_0LF1LE_1RF0RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA0LD_0LE0LF_1LA1LG_0RA1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA0RD_0RE0RF_1RA1RG_0LA1LB_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1203_11 : ~halts (TM_from_str "1RB0LC_1LC1RG_---1LD_0LE0LA_1LF1RB_1LA0LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_---1RD_0RE0RA_1RF1LB_1RA0RG_1LG1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD1RA_---1LE_1RA0LF_1LG1LA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD1LA_---1RE_1LA0RF_1RG1RA_0RE0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_0LB1RE_0RF0RG_1LF0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_0RB1LE_0LF0LG_1RF0LE_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LC_1RG0RF_---1RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RA_1LE1RC_1LG0LF_---1LG_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1RC_1LA1LD_0RG1RF_1RC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1LC_1RA1RD_0LG1LF_1LC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0RD_0LE---_1RF0RF_1LG1RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0LD_0RE---_1LF0LF_1RG1LG_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_17 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LA0RD_1LE1RD_1LF0RG_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RA0LD_1RE1LD_1RF0LG_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1203_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LD_0LA0RE_0RA1LC_0RG1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RD_0RA0LE_0LA1RC_0LG1RG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_19 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RB_1RC1LE_0LA0LD_0RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LB_1LC1RE_0RA0RD_0LG1LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_20 : ~halts (TM_from_str "1RB0LC_1RC1RC_1LD0RG_0LE0LD_0LF0LA_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LC_1RD0LG_0RE0RD_0RF0RA_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD0RC_1LA0RE_1LC1RA_0RE0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD0LC_1RA0LE_1RC1LA_0LE0LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_22 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG1LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_23 : ~halts (TM_from_str "1RB0LD_0LC0LE_0LC1LD_1LA0LA_1RG1RF_1RE---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RE_0RC1RD_1RA0RA_1LG1LF_1LE---_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1203_24 : ~halts (TM_from_str "1RB0LD_0LC1LD_---0RD_1LA0LE_1LF1LB_1RG0RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RD_---0LD_1RA0RE_1RF1RB_1LG0LA_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
