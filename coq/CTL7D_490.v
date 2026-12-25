(* CTL7D_490.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 490) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD1LG_0RE1RB_1RF---_1RG1LA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD1RG_0LE1LB_1LF---_1LG1RA_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LA_1RE1RA_1LG0LB_1RD---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0RA_1LE1LA_1RG0RB_1LD---_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LC_1LE0LB_1LA0LB_0RC1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0RC_1RE0RB_1RA0RB_0LC1LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LC_1LE0LF_1LA0LB_0RC1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0RC_1RE0RF_1RA0RB_0LC1LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LC_1LE1LD_1LA0LB_0RC1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0RC_1RE1RD_1RA0RB_0LC1LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0LD_1LE---_1LA0LB_0RG1RB_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0RD_1RE---_1RA0RB_0LG1LB_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_490_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_1LE0LE_0RB0LF_1RC0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_1RE0RE_0LB0RF_1LC0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_490_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD---_1LE0LA_1LA0LD_0RG0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD---_1RE0RA_1RA0RD_0LG0RF_1LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_09 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD1LF_1LE1RD_1LA0LA_0LB---_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_0RD1RF_1RE1LD_1RA0RA_0RB---_0RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_10 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RD_1LE0RF_---0LA_0LA0RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD1LD_1RE0LF_---0RA_0RA0LA_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_11 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD0RF_1RE0LF_1LD1RB_1LD0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD0LF_1LE0RF_1RD1LB_1RD0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_12 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1RB_1LE1RB_1LF0LF_0LA---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1LD1LB_1RE1LB_1RF0RF_0RA---_0RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_0LD0LA_1RE---_1RF0LB_1LE0RB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_0RD0RA_1LE---_1LF0RB_1RE0LB_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_14 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD1LC_1LE0LA_1LE1RF_---1LB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD1RC_1RE0RA_1RE1LF_---1RB_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_15 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD0LB_1RE---_0RE1RF_1LA1RE_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1RD0RB_1LE---_0LE1LF_1RA1LE_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_16 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD1RE_0RB---_1RF0LE_1LA0RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1RD1LE_0LB---_1LF0RE_1RA0LD_0RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_17 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD0LA_1RE0RD_1LF0LF_---1LA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD0RA_1LE0LD_1RF0RF_---1RA_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_18 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD0LF_1LE0RB_---1LF_1LC1LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD0RF_1RE0LB_---1RF_1RC1RA_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_19 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1LD_1LC0RE_0RF0LF_0LA---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD1RD_1RC0LE_0LF0RF_0RA---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_20 : ~halts (TM_from_str "1RB0LG_0RC1LB_1RD1LD_1LC0RE_0RF0LF_0LA---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RB_1LD1RD_1RC0LE_0LF0RF_0RA---_1LE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_21 : ~halts (TM_from_str "1RB0LG_0RC1LC_0LD1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_0RD1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_22 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD1LF_1LE0LA_1LA0LC_0RD0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_0LD1RF_1RE0RA_1RA0RC_0LD0RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_23 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LC_0RE0LF_1LA0LB_---1RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1LD1RC_0LE0RF_1RA0RB_---1LE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_490_24 : ~halts (TM_from_str "1RB0LG_0RC1LD_0RD0RA_1LE1RA_1LF0LD_0LB---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RD_0LD0LA_1RE1LA_1RF0RD_0RB---_1RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
