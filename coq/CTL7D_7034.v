(* CTL7D_7034.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7034) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_00 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_0RE0RD_1LF1RE_1RA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD0RF_0LE0LD_1RF1LE_1LA0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_01 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0RC_1LE0RF_1LF0LE_0LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0LC_1RE0LF_1RF0RE_0RA0LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_02 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LF_0RE0RF_1LF1RG_1LC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD0RF_0LE0LF_1RF1LG_1RC0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_03 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LE_0RD1RA_---1LF_0LD1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD0RE_0LD1LA_---1RF_0RD1RG_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RD1LB_1RE0LA_0LB1RF_1LD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1LD1RB_1LE0RA_0RB1LF_1RD0LG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_05 : ~halts (TM_from_str "1RB1LD_0LC1LD_1LF0RD_1LA0RE_0RG1RC_1LD0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RD_1RF0LD_1RA0LE_0LG1LC_1RD0RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_06 : ~halts (TM_from_str "1RB1LD_1LB1LC_1RA0RA_1RE1RD_1LB0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_1LA0LA_1LE1LD_1RB0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_07 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RE0RB_1LC0LB_---1RF_1RG0RE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0LE0LB_1RC0RB_---1LF_1LG0LE_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_0RD0LF_1LD1LA_---0RC_0LF1LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0LD0RF_1RD1RA_---0LC_0RF1RG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RF_0LA1RD_1RB0LB_0RG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LF_0RA1LD_1LB0RB_0LG1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_10 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_1LA1RD_0LD1LF_1LC1RG_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_1RA1LD_0RD1RF_1RC1LG_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_11 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD0RC_1LA0RF_0LF1RD_1LG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_0LD0LC_1RA0LF_0RF1LD_1RG1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7034_12 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RF_0LD1LA_0LA0LE_---0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1LF_0RD1RA_0RA0RE_---0LG_1RG0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7034_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_1LA0LA_0RD1RF_---1LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LE_1RA0RA_0LD1LF_---1RB_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1RE0LG_0LC1RA_---1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1LE0RG_0RC1LA_---1LE_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_15 : ~halts (TM_from_str "1RB1LG_0LC---_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_16 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD1LC_1LE0RF_1RF0LE_1LB0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD1RC_1RE0LF_1LF0RE_1RB0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7034_17 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0RF0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0LF0RA_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_18 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0RC_1RE1RB_0RF0LF_1LG0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD0LC_1LE1LB_0LF0RF_1RG0RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_19 : ~halts (TM_from_str "1RB1RA_0LC1RE_0RD0LB_1RA---_1LC0RF_0RG0RA_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0LD0RB_1LA---_1RC0LF_0LG0LA_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_20 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LC1LD_0RE1LB_0LA1RA_---0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RC1RD_0LE1RB_0RA1LA_---0RG_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_21 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LE1LB_0RC1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RE1RB_0LC1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7034_22 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1RE_0RA0RB_0RF0LC_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1LE_0LA0LB_0LF0RC_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7034_23 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_0LC0LB_1LF0RA_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_0RC0RB_1RF0LA_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7034_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_0LE1RF_0LF0LC_1LB0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_0RE1LF_0RF0RC_1RB0RG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
