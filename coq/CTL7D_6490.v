(* CTL7D_6490.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6490) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_00 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RB_1LA0RF_1RF---_0LG1LF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LB_1RA0LF_1LF---_0RG1RF_1RD0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_01 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1LA0RG_1RF0LC_1RC---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1LG_1RA0LG_1LF0RC_1LC---_1RE0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LB0LF_1LD---_1LB1LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LA_1RB0RF_1RD---_1RB1RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_03 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RC_0LE0RE_0LA0RF_1RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LC_0RE0LE_0RA0LF_1LG---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC0LE_1LF1LG_---0LB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD0LB_1RC0RE_1RF1RG_---0RB_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6490_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0LC_0LE0LE_1RG1LF_1LB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0RC_0RE0RE_1LG1RF_1RB0LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_0LE1RE_1LC1RG_0LB1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_0RE1LE_1RC1LG_0RB1LC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0LF_0RD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0RF_0LD1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RA_1LE1RF_0LA1LF_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LA_1RE1LF_0RA1RF_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RG_1LE1RF_0LA1LE_0LA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LG_1RE1LF_0RA1RE_0RA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_10 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LE0RD_1LB0RF_1RD0LE_1LE0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RE0LD_1RB0LF_1LD0RE_1RE0LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_11 : ~halts (TM_from_str "1RB0LG_0LC1LB_1RE1LD_1LA0LD_1RE0RF_1LB0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RB_1LE1RD_1RA0RD_1LE0LF_1RB0LE_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LG_1RE0RE_0RF0LB_1LF0LA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RG_1LE0LE_0LF0RB_1RF0RA_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6490_13 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0LC0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0RC0RA_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA0LD_1LF0RB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA0RD_1RF0LB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_15 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_0LE0RB_0LB1LA_1LE0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RC_0RE0LB_0RB1RA_1RE0LB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_16 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF0RD_1RE---_0RB1RG_1LE0LF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_1RF0LD_1LE---_0LB1LG_1RE0RF_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_17 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD1RG_0LE0LA_---1LF_1LC0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD1LG_0RE0RA_---1RF_1RC0RF_0LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_18 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0LF_1RE0LG_0LF1RG_0LC1LF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_0LD0RF_1LE0RG_0RF1LG_0RC1RF_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_19 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1RD_1LD1LE_1LC0LC_0LE1RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0LF1LD_1RD1RE_1RC0RC_0RE1LG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6490_20 : ~halts (TM_from_str "1RB0RC_0LC0RE_---0LD_1RE0LG_1LB1RF_1RG0RA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_---0RD_1LE0RG_1RB1LF_1LG0LA_1RD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_21 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0LG_1LF---_0LG1LF_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0RG_1RF---_0RG1RF_0LB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_22 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE0LF_0LB1RD_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE0RF_0RB1LD_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6490_23 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LE0LD_1LC1RG_0RF0LD_1RD1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RF_0RE0RD_1RC1LG_0LF0RD_1LD1LC_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6490_24 : ~halts (TM_from_str "1RB0RC_1LC---_1LE1LD_1RA0RE_1LF0LC_0RG0LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RE1RD_1LA0LE_1RF0RC_0LG0RA_1LD1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
