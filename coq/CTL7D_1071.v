(* CTL7D_1071.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1071) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1071_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD---_1RE0LB_1RF1RE_0RG0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD---_1LE0RB_1LF1LE_0LG0RF_1RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RD_0LA0LF_0LB1LG_0RF1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LD_0RA0RF_0RB1RG_0LF1RD_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_1RE1LC_1LC0LB_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LF_1LE1RC_1RC0RB_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RG_1RE1LC_1LF0LB_0RA1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0LG_1LE1RC_1RF0RB_0LA1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0LF_0LB1LG_0RF1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0RF_0RB1RG_0LF1RD_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_1LA1RC_0LF0LG_1LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_1RA1LC_0RF0RG_1RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1071_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_1LA0RC_0LA1RB_0RG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LF_1RA0LC_0RA1LB_0LG1RA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1LB0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1RB0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1LB0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1RB0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RE_1LA0RB_0LA0LF_1RG0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LE_1RA0LB_0RA0RF_1LG0LF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RF_1LA---_0LA0RB_0LA1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LF_1RA---_0RA0LB_0RA1LG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RF_1LA---_0LA0RF_0LA1RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LF_1RA---_0RA0LF_0RA1LG_0RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RF_1LA1RG_0LA0RF_0LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LF_1RA1LG_0RA0LF_0RA0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD0RF_1LA1RG_0LA0RF_0LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD0LF_1RA1LG_0RA0LF_0RA0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RB_1LA0RG_0LF0LA_---1LG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LB_1RA0LG_0RF0RA_---1RG_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_15 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RC_1LB0RC_0LA0LF_1RD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LC_1RB0LC_0RA0RF_1LD0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_16 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RC_1LB0RC_0LA1LF_0LE0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RE_1LD1LC_1RB0LC_0RA1RF_0RE0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_17 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD0RB_1LA---_1LC1LG_1LG1RA_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0RD0LB_1RA---_1RC1RG_1RG1LA_0LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_18 : ~halts (TM_from_str "1RB1LE_0RC0LF_0LD0RB_1LA---_1LC1LG_1LG1RA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0RD0LB_1RA---_1RC1RG_1RG1LA_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_19 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD0LA_0RE1RC_1LA---_1LG1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0LD0RA_0LE1LC_1RA---_1RG1RF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_20 : ~halts (TM_from_str "1RB1LE_0RC0LF_0RD1RA_0RE---_1RF0LA_1LG1LF_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_0LD1LA_0LE---_1LF0RA_1RG1RF_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_21 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LA1LD_0LC0LG_0RD1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RA1RD_0RC0RG_0LD1LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_22 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LA1LD_0LD0LG_0RD1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RA1RD_0RD0RG_0LD1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_23 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LE---_1LG1RB_0RE1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RE---_1RG1LB_0LE1RC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1071_24 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_0LA0LC_1LA1LB_0LG0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_0RA0RC_1RA1RB_0RG0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
