(* CTL7D_6099.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6099) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0RF_0RE1LD_0RA0LF_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0LF_0LE1RD_0LA0RF_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_01 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LD1RD_0RF1LE_0LD0LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RE_1RD1LD_0LF1RE_0RD0RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_02 : ~halts (TM_from_str "1RB1RC_0RC1RD_0LD1RA_1LE0RG_1LF0LE_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_0RD1LA_1RE0LG_1RF0RE_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_03 : ~halts (TM_from_str "1RB1RC_1LB0RA_1RD0LB_1LE1RA_1LA0LF_---0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1LD0RB_1RE1LA_1RA0RF_---0RG_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_04 : ~halts (TM_from_str "1RB1RC_1LB0RC_1RA0LD_1LC1LE_0RB0LF_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LC_1LA0RD_1RC1RE_0LB0RF_1RA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_05 : ~halts (TM_from_str "1RB1RC_1LC0LB_1LF0RD_1RE1RD_1LB1RA_0RE1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RB_1RF0LD_1LE1LD_1RB1LA_0LE1RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6099_06 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD0LB_1RA0RD_1LF1LG_1RE0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD0RB_1LA0LD_1RF1RG_1LE0LC_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_0LE0LF_0RA---_0LG1LF_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_0RE0RF_0LA---_0RG1RF_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_08 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RA0RD_1LG1LE_0LF1LD_0RA1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LA0LD_1RG1RE_0RF1RD_0LA1RF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_---1RA_1RE1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_---1LA_1LE1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_10 : ~halts (TM_from_str "1RB1RC_1RC0RC_0RD0RA_1LE1RD_1LF1LG_---0LD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_0LD0LA_1RE1LD_1RF1RG_---0RD_0RA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_11 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD0RC_0RE0LG_1LF0RA_1LD---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD0LC_0LE0RG_1RF0LA_1RD---_1RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_12 : ~halts (TM_from_str "1RB1RD_0LC0LB_0RF0LD_1RE1RF_1LB1LA_0RD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RB_0LF0RD_1LE1LF_1RB1RA_0LD0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_13 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RA1LC_1RA0RE_0RA1LF_0LB0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RG_1LA1RC_1LA0LE_0LA1RF_0RB0RE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_14 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RA_1LE1RG_1RC0LF_0RG0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LA_1RE1LG_1LC0RF_0LG0RE_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6099_15 : ~halts (TM_from_str "1RB1RD_0RC0LD_0LD1RC_1LE0RF_0RF0LB_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RD_0RD1LC_1RE0LF_0LF0RB_1LA1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_16 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_1LD0RF_0RG0RD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_1RD0LF_0LG0LD_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_17 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RA_1LE1RA_0RC0LF_0LE0LD_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RG0LA_1RE1LA_0LC0RF_0RE0RD_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_18 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RE0LD_0RG0LB_0RF---_0LA1RD_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_19 : ~halts (TM_from_str "1RB1RD_1LC1RF_---0LD_1RE1RB_0LB0RB_1RA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_---0RD_1LE1LB_0RB0LB_1LA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LC1LD_0RE1LE_0RF0RG_1LD1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RC1RD_0LE1RE_0LF0LG_1RD1LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_21 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0RF_0RF1LE_0LE1RA_1LF0RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0LF_0LF1RE_0RE1LA_1RF0LG_0LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6099_22 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB0RF_0RE0LB_1RB0RF_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB0LF_0LE0RB_1LB0LF_1LG0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6099_23 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1LC_0RE0LC_1RF0RA_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD1RC_0LE0RC_1LF0LA_---0LG_1LB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6099_24 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RF1LD_1RA0LF_1RA---_1RE0LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_0LF1RD_1LA0RF_1LA---_1LE0RG_0RD0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
