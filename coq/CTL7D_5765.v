(* CTL7D_5765.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5765) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_00 : ~halts (TM_from_str "1RB1RA_1LC1RF_0RA0LD_1LE0RA_0LB0LC_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0LA0RD_1RE0LA_0RB0RC_1LD0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_0RA1LE_0RG0LF_0RC0LB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_0LA1RE_0LG0RF_0LC0RB_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1LE_1LC0RD_0RA0LF_1RE0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1RE_1RC0LD_0LA0RF_1LE0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5765_04 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1LA_0LE1RG_0RF0LB_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1RA_0RE1LG_0LF0RB_0LA0LG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1RC_0RB1LE_1LG0LD_---1RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD1LC_0LB1RE_1RG0RD_---1LG_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_06 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RG_0LE0RA_0RB0LF_1LG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD1LG_0RE0LA_0LB0RF_1RG---_1RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_07 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD0RA_1LD0LE_1LF---_0RB1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RA_0RD0LA_1RD0RE_1RF---_0LB1RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_08 : ~halts (TM_from_str "1RB1RC_0RC1LB_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RB_1RD1LC_0RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_09 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD0RB_0LE0RA_1LF1RB_0LG---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD0LB_0RE0LA_1RF1LB_0RG---_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_10 : ~halts (TM_from_str "1RB1RC_1LA---_1RD1LC_1LF0RE_1RD1RA_0RG0LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LD1RC_1RF0LE_1LD1LA_0LG0RF_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1LC_1LF0RE_1RD1RA_0RG0LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LD1RC_1RF0LE_1LD1LA_0LG0RF_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD1RA_---1LE_0RA0LF_1LG1LE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD1LA_---1RE_0LA0RF_1RG1RE_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RF1LD_1LE0LD_1LC1LE_---0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LF1RD_1RE0RD_1RC1RE_---0LB_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_14 : ~halts (TM_from_str "1RB1RC_1LC1RC_0RG1LD_0RE0LF_1LF1RE_1RB1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_0LG1RD_0LE0RF_1RF1LE_1LB1RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_15 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_0RA1LD_1LF0RF_---1LG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LA0RD_0LA1RD_1RF0LF_---1RG_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_16 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD1RB_1LE1LC_0LG1LF_1RC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_1RD1LB_1RE1RC_0RG1RF_1LC0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_17 : ~halts (TM_from_str "1RB1RD_0LC1LG_1LD1LB_0RE1LD_1RF0LD_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RG_1RD1RB_0LE1RD_1LF0RD_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5765_18 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RG1LD_1RA0LE_---0LF_0LG0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LG1RD_1LA0RE_---0RF_0RG0RC_1LD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5765_19 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RG1LD_1RA0LE_---0LF_0LD0LC_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_1LG1RD_1LA0RE_---0RF_0RD0RC_1RG0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_20 : ~halts (TM_from_str "1RB1RD_0RC0LE_0LD1LG_1LB---_0LF1LF_0LG0LA_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0RD1RG_1RB---_0RF1RF_0RG0RA_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5765_21 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD---_0RE0RE_1LF0RD_0LF1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_1RD---_0LE0LE_1RF0LD_0RF1RA_0LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_22 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA1LE_---1RA_1LG0RF_0LA1RE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA1RE_---1LA_1RG0LF_0RA1LE_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_23 : ~halts (TM_from_str "1RB1RD_1LC0RC_---0RA_1LE1RA_1RF0LE_1LG1LF_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_---0LA_1RE1LA_1LF0RE_1RG1RF_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5765_24 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LF1RA_1LB0RE_1LD0RD_0LG1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RF1LA_1RB0LE_1RD0LD_0RG1RC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
