(* CTL7D_6690.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6690) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE1LA_1LA0LG_1RB1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE1RA_1RA0RG_1LB1LD_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF1LD_0RE1LB_---0LC_1RA0RA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF1RD_0LE1RB_---0RC_1LA0LA_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_1LD0LG_1LE1LD_0RF0LD_0RA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1RD0RG_1RE1RD_0LF0RD_0LA1LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6690_03 : ~halts (TM_from_str "1RB0RD_0RC0RE_0LD1LF_1LA1LC_1RA1LG_1LC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_0RD1RF_1RA1RC_1LA1RG_1RC0RG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6690_04 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RF_0RE0LE_1LD1LA_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA0LF_0LE0RE_1RD1RA_1RE0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_05 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LD1LB_1RE1LF_1RF1RA_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RD1RB_1LE1RF_1LF1LA_1LA0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_06 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RF0RB_1LE0LC_1RD0LD_0LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0LF0LB_1RE0RC_1LD0RD_0RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_07 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RF0RB_1LE1RG_0LB0LD_1RD0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0LF0LB_1RE1LG_0RB0RD_1LD0LF_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6690_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_09 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LF_0LE1RA_0LB1LE_0RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RF_0RE1LA_0RB1RE_0LG0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6690_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF0LD_0RE0LA_1LB---_1LB1RA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LF0RD_0LE0RA_1RB---_1RB1LA_1RE1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RA0LD_0RE0LB_0LB0RD_1RG---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1LA0RD_0LE0RB_0RB0LD_1LG---_0RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6690_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1LE0LD_1RA1LG_1RE1LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_1RE0RD_1LA1RG_1LE1RF_1RF0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_13 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RA_1LE0LE_1RB0LD_1LB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD0LA_1RE0RE_1LB0RD_1RB0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_14 : ~halts (TM_from_str "1RB0RG_0LC---_1LE1LD_0LE0LD_1RF1LC_0RA1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE1RD_0RE0RD_1LF1RC_0LA1LG_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_15 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD0RE_1LE0LF_0RA0LF_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_1LD0LE_1RE0RF_0LA0RF_1LA0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_16 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_1LE0RD_0LE1LA_1RD1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LA_1RE0LD_0RE1RA_1LD1RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_17 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RA_1RE0RF_0LF0LE_1RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LA_1LE0LF_0RF0RE_1LA1LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_18 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RE1RD_0LF0RE_1LB1RC_---1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1LE1LD_0RF0LE_1RB1LC_---1RG_0RA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_19 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LE0LF_1LB0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RE0RF_1RB0RF_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_20 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RF1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LF1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_21 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1LG_---1LE_1LG1LF_0LE1LA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1RG_---1RE_1RG1RF_0RE1RA_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_22 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_1LE1RC_1LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_1RE1LC_1RG0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_23 : ~halts (TM_from_str "1RB1LC_0LC0RG_1RA0LD_1LE0RD_1RF1LA_1RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_1LA0RD_1RE0LD_1LF1RA_1LD0RE_1LF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6690_24 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_0LE---_1LA1LE_0RD0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RA_0RE---_1RA1RE_0LD0LG_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
