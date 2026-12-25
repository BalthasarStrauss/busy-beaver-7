(* CTL7D_1073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1073) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_00 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA1RE_0LF---_1LC0LB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA1LE_0RF---_1RC0RB_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_01 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RF_1LE1LG_0RF0LD_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD0LF_1RE1RG_0LF0RD_1RA0RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_02 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1LG_0LE---_1RB0LF_1RG0LG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1RG_0RE---_1LB0RF_1LG0RG_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1073_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RA_1LB0LD_0LD0LF_1LC1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LA_1RB0RD_0RD0RF_1RC1RG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1073_04 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RA_1LB0LD_0LD0LF_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LA_1RB0RD_0RD0RF_1RG1RA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_05 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LA_1LE1RF_1LF1LE_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0RA_1RE1LF_1RF1RE_1LG0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1073_06 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RF_1LA0LA_1LD1LG_0RC1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0LF_1RA0RA_1RD1RG_0LC1LC_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RG_1LA1LC_0LF---_1LG0RF_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_0RD0LG_1RA1RC_0RF---_1RG0LF_0LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RG_1LA1LG_1LF---_1RF0LD_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_0RD0LG_1RA1RG_1RF---_1LF0RD_0RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LA---_0LF0RG_0RB0LE_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0RA_1RA---_0RF0LG_0LB0RE_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LF_0RA0RC_1RA0LA_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0RF_0LA0LC_1LA0RA_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_11 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LG_1RA0LD_0LF1LE_0LD---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0RG_1LA0RD_0RF1RE_0RD---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RA_0RA---_0LF0LG_1LG0LB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LA_0LA---_0RF0RG_1RG0RB_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_13 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_0RA1LA_0LF0LD_---0LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LC_0LA1RA_0RF0RD_---0RG_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_14 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_0RA1LA_0LF0LD_---0LG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LC_0LA1RA_0RF0RD_---0RG_1LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_15 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RC_1RA0RG_---0LF_0RB0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LC_1LA0LG_---0RF_0LB0RG_1RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_16 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RE_1LE0LD_1RF0LA_0RG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LE_1RE0RD_1LF0RA_0LG1LA_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_17 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0LF_1LE0RB_1LF1LD_0RF0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0RF_1RE0LB_1RF1RD_0LF0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_18 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RF_1LA1RG_0LA0RF_0LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0LF_1RA1LG_0RA0LF_0RA0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_19 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RG_1LA0LF_0LF1LD_0RF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LG_1RA0RF_0RF1RD_0LF1RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_20 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RG_1LA0LF_1RE1LD_0RF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD1LG_1RA0RF_1LE1RD_0LF1RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_21 : ~halts (TM_from_str "1RB1LE_0RC0RD_0LD---_1LA1RD_0LF1LG_0LC0LF_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_0RD---_1RA1LD_0RF1RG_0RC0RF_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_22 : ~halts (TM_from_str "1RB1LE_0RC0RD_0LD1RB_1RE0LA_1LA1LF_0LE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_0RD1LB_1LE0RA_1RA1RF_0RE1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1073_23 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RE_0LC0RF_---0LF_1LC1LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LE_0RC0LF_---0RF_1RC1RG_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1073_24 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RE_1LD1RA_0LF0LA_0LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LE_1RD1LA_0RF0RA_0RA1RG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
