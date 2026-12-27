(* CTL7D_3572.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3572) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0LA1LF_1RF0LG_1LD0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LE_0RA1RF_1LF0RG_1RD0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RF_1LE0LE_1RB0LD_1LA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LF_1RE0RE_1LB0RD_1RA1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD---_1LE1RF_1LA1LF_0LG1RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD---_1RE1LF_1RA1RF_0RG1LG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LA_1LE1RG_1LF1RF_1LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0RA_1RE1LG_1RF1LF_1RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3572_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RF_1RC0RG_1LA0LE_0LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LF_1LC0LG_1RA0RE_0RA0RF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RA_1LC1LF_1RG0LF_1LA1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LA_1RC1RF_1LG0RF_1RA1RC_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LA_1LE1RF_1LC1LE_0RB0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RA_1RE1LF_1RC1RE_0LB0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3572_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA1RE_1RF0LA_1LE---_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA1LE_1LF0RA_1RE---_0RF0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_08 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RA_1LA1LA_1LF---_0LA0LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0LA_1RA1RA_1RF---_0RA0RG_0RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_09 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RG_1LB0RE_0LF0RA_1RB1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD1LG_1RB0LE_0RF0LA_1LB1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_10 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD1RG_0LE---_1LB1LF_1RC1LE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1LD1LG_0RE---_1RB1RF_1LC1RE_1RA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LD0LE_1LA0LA_1LF0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RD0RE_1RA0RA_1RF0LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LG_0RA---_1LA0LG_1RF1RD_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0RG_0LA---_1RA0RG_1LF1LD_1RE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3572_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LE---_1RG1LA_1LE0LA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LF_1RE---_1LG1RA_1RE0RA_1LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RF_0LE1LD_1LB1LC_0RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LF_0RE1RD_1RB1RC_0LA0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_15 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LD1LC_1RE1LC_0RF0RB_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0RD1RC_1LE1RC_0LF0LB_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_16 : ~halts (TM_from_str "1RB0LE_1LC---_0LG1RD_0RF1LA_1RD0LD_1LC1RD_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0RG1LD_0LF1RA_1LD0RD_1RC1LD_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_17 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_0LE0RE_1RF0LF_0RG1LA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LD_0RE0LE_1LF0RF_0LG1RA_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_18 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RD1RC_1LA1RF_1LA0LA_0RG---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LD1LC_1RA1LF_1RA0RA_0LG---_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_20 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_21 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_1RA0LD_1LF1LA_1LG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RD1RA_1LA0RD_1RF1RA_1RG1LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3572_22 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD0LC_0RE1RF_0LB1RA_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD0RC_0LE1LF_0RB1LA_0LA1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_23 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_0RF1RG_1LD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_0LF1LG_1RD0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3572_24 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1RA0LC_1RF1RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1LA0RC_1LF1LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
