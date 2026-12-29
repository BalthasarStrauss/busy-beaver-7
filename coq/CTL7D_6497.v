(* CTL7D_6497.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6497) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_00 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RG1RD_---0LE_0RA1LF_0LB0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LG1LD_---0RE_0LA1RF_0RB0RG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_0LD0LG_---1RE_1LB0LE_0RG1LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_0RD0RG_---1LE_1RB0RE_0LG1RA_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_02 : ~halts (TM_from_str "1RB0RD_0RC1LD_0LC1RD_1LE0RE_1LF1RA_1LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_0RC1LD_1RE0LE_1RF1LA_1RB0RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_0RA1LB_0LC1RE_0RF1RE_1RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_0LA1RB_0RC1LE_0LF1LE_1LA0LG_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_04 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LA0LE_1LD1RB_1RF0LA_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_0RA0RE_1RD1LB_1LF0RA_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_05 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_0RE0LE_1LD1LA_1LE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_0LE0RE_1RD1RA_1RE0LG_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_06 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LB_0RE0LB_1LB0RA_0RB1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1RB_0LE0RB_1RB0LA_0LB1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_07 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD1LC_1RA0LC_0RD1RF_0RG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD1RC_1LA0RC_0LD1LF_0LG0LB_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_08 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0LD_1RA1LC_0LC1RF_0RG0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0RD_1LA1RC_0RC1LF_0LG0LD_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_09 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA1RG_0RF1RE_1RD1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA1LG_0LF1LE_1LD1LA_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_10 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_11 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD1RA_1LE0LG_1RB0LE_0RC1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD1LA_1RE0RG_1LB0RE_0LC1LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_12 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LF0RD_1RG0LE_1LF0LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1RF0LD_1LG0RE_1RF0RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_13 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA0RD_0LB0LE_1LD1RG_1RE---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA0LD_0RB0RE_1RD1LG_1LE---_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF0LD_1RA0LE_0RF1LA_0RG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF0RD_1LA0RE_0LF1RA_0LG0RB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_15 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LA_1RE0RB_1RF---_1LG0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RA_1LE0LB_1LF---_1RG0RG_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_16 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1LD_0LB0LE_1LD1RF_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LC1RD_0RB0RE_1RD1LF_0LA0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_17 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD---_0LE1LD_0RA1RC_0RG1RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_0RD---_0RE1RD_0LA1LC_0LG1LF_1LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_18 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD---_1LE0RD_1LF0LD_1LA0RE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD---_1RE0LD_1RF0RD_1RA0LE_1LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_19 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RG0LD_1RE0LA_1LF---_1LG1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LG0RD_1LE0RA_1RF---_1RG1LD_1RB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_0LE0RC_1LF0LA_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_0RE0LC_1RF0RA_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1RC0LE_1LF0LA_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_1LC0RE_1RF0RA_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6497_22 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1RE0LD_1LF0RE_0LC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_1LE0RD_1RF0LE_0RC0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_23 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RB1LD_1LE---_0RF0LG_0RG0LC_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_0LB1RD_1RE---_0LF0RG_0LG0RC_0RA1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6497_24 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0RE0LG_1LF0LC_0LA---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD0RF_0LE0RG_1RF0RC_0RA---_1LB0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
