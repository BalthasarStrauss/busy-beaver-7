(* CTL7D_6320.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6320) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_00 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_1LE1RD_1LA1LF_0RD0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_1RE1LD_1RA1RF_0LD0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1LD_1LE1LG_0RB1LA_1LC1RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LA1RD_1RE1RG_0LB1RA_1RC1LF_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1LD_0LE1LA_1RF0LB_1RG1RC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LF1RD_0RE1RA_1LF0RB_1LG1LC_0RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_03 : ~halts (TM_from_str "1RB---_0RC0LD_1LD1RE_1RC0LF_1LB0RG_0LG1LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD1LE_1LC0RF_1RB0LG_0RG1RE_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_04 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_0RE1LA_1LF1RD_0LF1RB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_0LE1RA_1RF1LD_0RF1LB_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_05 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE0LA_0LE1RC_1LF0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE0RA_0RE1LC_1RF0LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_07 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1RD_0RB0RD_0LF1RF_0LC0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1LD_0LB0LD_0RF1LF_0RC0LA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_08 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LB_1LE0RF_0LD0LC_0LF1RA_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RB_1RE0LF_0RD0RC_0RF1LA_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_09 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1LE0RB_0LD0LF_0LG0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LC_1RE0LB_0RD0RF_0RG0RA_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_1LA0RG_0RF1LF_1LE1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---1RD_1RA0LG_0LF1RF_1RE1LG_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE1LG_0RB0LF_1LA---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE1RG_0LB0RF_1RA---_0LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_12 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LD_0RE1RG_1LB1RF_1RD0RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RD_0LE1LG_1RB1LF_1LD0LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_13 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1LD_1LF0RE_1RC1RD_1RA1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RC1RD_1RF0LE_1LC1LD_1LA1RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD---_1RE1LG_0LF0LE_1LA1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD---_1LE1RG_0RF0RE_1RA1RF_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_15 : ~halts (TM_from_str "1RB0LE_0RC---_1LC1RD_1LF0LA_1RA0RG_0RE1LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RC1LD_1RF0RA_1LA0LG_0LE1RD_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6320_16 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RF_1LE1LA_0RB0LD_1LE0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LF_1RE1RA_0LB0RD_1RE0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_17 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RD_1RC1RG_0RE1LF_1RB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LD_1LC1LG_0LE1RF_1LB0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_18 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1RF_1LE---_0LF0RE_0RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1LF_1RE---_0RF0LE_0LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6320_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RC_1LA0RA_0RA0LA_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LC_1RA0LA_0LA0RA_1LG1LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_20 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0RD_1LF1LA_0RC1LA_1RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0LD_1RF1RA_0LC1RA_1LG0LF_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_21 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD1RB_1LA---_1LG0RF_1RE0LD_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD1LB_1RA---_1RG0LF_1LE0RD_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RF_1RA1LD_0RB1LE_0RG1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LF_1LA1RD_0LB1RE_0LG1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_23 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA0LG_0LD0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA0RG_0RD0LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6320_24 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA0LG_0LD1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA0RG_0RD1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
