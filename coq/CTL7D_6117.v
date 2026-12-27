(* CTL7D_6117.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6117) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_0RD0LF_1LE1RB_1LC0LG_1LA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0LD0RF_1RE1LB_1RC0RG_1RA0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0RD0LA_1LB0LF_---0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LC_0LD0RA_1RB0RF_---0RG_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LG_0LD1RA_0RC0RF_1LB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1RG_0RD1LA_0LC0LF_1RB0LE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LC_0RE0LC_1RF0RE_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RC_0LE0RC_1LF0LE_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RB_1RB0RA_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LB_1LB0LA_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_05 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LD1RC_0RE1LB_0RF1RE_1LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RD1LC_0LE1RB_0LF1LE_1RG0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_06 : ~halts (TM_from_str "1RB1LF_0LC0LA_1RD1LB_0LE1RC_1RA0RE_0RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1LD1RB_0RE1LC_1LA0LE_0LG0RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_07 : ~halts (TM_from_str "1RB1LF_0LC0RF_0LA0RD_1RE---_1LB1RD_0LG0RE_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0RA0LD_1LE---_1RB1LD_0RG0LE_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_08 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RF_1LE1RE_0LG1RA_0LG0LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LF_1RE1LE_0RG1LA_0RG0RF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RF0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LF0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_10 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RB_1LE1RC_---1LF_0RD0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LA_1RD0LB_1RE1LC_---1RF_0LD0RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_11 : ~halts (TM_from_str "1RB1LF_1LC---_0RG1LD_0RE1LG_0RF1RE_1LB0LD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LG1RD_0LE1RG_0LF1LE_1RB0RD_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_12 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RD0LB_1RE0RE_1LB1RD_0LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LD0RB_1LE0LE_1RB1LD_0RG1RB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6117_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE0LD_1LE---_1RA0LG_0LG0RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE0RD_1RE---_1LA0RG_0RG0LF_1RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_0LE0LG_0RF1RA_0RB---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RD0RC_0RE0RG_0LF1LA_0LB---_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LG_1RB0RA_0LC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LE0RD_1RA0RG_1LB0LA_0RC0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_16 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD0LB_1LF0RE_1RA1RE_---1LB_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0LD0RB_1RF0LE_1LA1LE_---1RB_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_17 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RB_1RE0RB_1LA0RG_0LA1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LB_1LE0LB_1RA0LG_0RA1RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1LA_1LE1LC_0LE0RA_1LG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1RA_1RE1RC_0RE0LA_1RG1LD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_19 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RC_1LA1LE_1RA0LD_0LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LC_1RA1RE_1LA0RD_0RG0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_20 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD---_1RE1RG_0LF1RA_0RD1LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD---_1LE1LG_0RF1LA_0LD1RA_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_21 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RG_1LE---_0RC1LF_0LA1LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LG_1RE---_0LC1RF_0RA1RE_1LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_22 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1LE0RD_1LA0LA_0RB0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1RE0LD_1RA0RA_0LB0RE_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6117_23 : ~halts (TM_from_str "1RB1LG_0LC---_0LB1RD_1RE0RD_0RF0LA_1LB0RF_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_0RB1LD_1LE0LD_0LF0RA_1RB0LF_1RG1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6117_24 : ~halts (TM_from_str "1RB1LG_0LC0LA_1RF1RD_1LE1RD_---1LB_0RD0RF_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1LF1LD_1RE1LD_---1RB_0LD0LF_1RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
