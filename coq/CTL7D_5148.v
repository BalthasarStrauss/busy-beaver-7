(* CTL7D_5148.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5148) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RE_0LB0LA_0RE1RF_0RG---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LE_0RB0RA_0LE1LF_0LG---_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RF_0RB1LE_0LD0LA_0RG1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LF_0LB1RE_0RD0RA_0LG1RB_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_02 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LG1RD_0RE---_1RF0LG_1RC1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RG1LD_0LE---_1LF0RG_1LC1LA_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LA1LD_0RA0LB_0LF---_0LG1LC_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RA1RD_0LA0RB_0RF---_0RG1RC_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5148_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_1RA1RC_1LF1LE_1RC0LE_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_1LA1LC_1RF1RE_1LC0RE_0RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5148_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD1LA_0RE---_1LF0LG_1LA0LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD1RA_0LE---_1RF0RG_1RA0RF_1LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1RB_1LE1LG_0LA1LD_0RB1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1LB_1RE1RG_0RA1RD_0LB1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1RB_1LE1LG_0LA1LD_0RB1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1LB_1RE1RG_0RA1RD_0LB1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RF1LD_0RA0LA_0LC---_0LF0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LF1RD_0LA0RA_0RC---_0RF0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5148_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_0RA0LD_1LF---_0LD0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LF1RD_0LA0RD_1RF---_0RD0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5148_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RF1LD_0RA0LD_1LF---_1RB0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LF1RD_0LA0RD_1RF---_1LB0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_11 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA1LF_1LA0LC_0LD1RG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_---1RD_0LA1RF_1RA0RC_0RD1LG_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_12 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RD_1RF0LE_1LB0LD_0RG---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD1LD_1LF0RE_1RB0RD_0LG---_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_13 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RE_1LA1RG_1RG0LF_0LE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LE_1RA1LG_1LG0RF_0RE1RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1LF_1RG1RA_0RC1LC_1LB1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1RF_1LG1LA_0LC1RC_1RB1RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LA_1LA0RF_1LC1LE_---1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RA_1RA0LF_1RC1RE_---1LG_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_16 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LA1LD_1LC---_0RG0LC_0LB1LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1RA1RD_1RC---_0LG0RC_0RB1RA_0LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_17 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LA0LD_1RE0RD_1RC---_1LA0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RA0RD_1LE0LD_1LC---_1RA0RC_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_18 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RG_1RE0LA_1LF0LC_1RA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1LG_1LE0RA_1RF0RC_1LA1RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5148_19 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1RE1RB_1LA1LG_0LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1LE1LB_1RA1RG_0RC1RE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_20 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD0RA_1RE1LF_0RF---_1LG0LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD0LA_1LE1RF_0LF---_1RG0RD_1RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_21 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0RA_1LE---_1LF1RB_1LG0LF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0LA_1RE---_1RF1LB_1RG0RF_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5148_22 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD0LE_1LC0RF_1LA---_0LB1LC_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD0RE_1RC0LF_1RA---_0RB1RC_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_23 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD1LE_1LE1RB_1LA0LD_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0RD1RE_1RE1LB_1RA0RD_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5148_24 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0LA_1RE0LE_0RF0RF_1LC1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD0RA_1LE0RE_0LF0LF_1RC1RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
