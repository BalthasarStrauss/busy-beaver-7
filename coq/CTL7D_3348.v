(* CTL7D_3348.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3348) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_0LF0RD_1LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_0RF0LD_1RG0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3348_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1LA0LG_0RC1RB_0LA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF1RD_1RA0RG_0LC1LB_0RA1RB_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_02 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0RG1RE_---0RF_1LG0RB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0LG1LE_---0LF_1RG0LB_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE1LD_---1RF_1RG0RG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1LE1RD_---1LF_1LG0LG_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_04 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LD1LA_0RE1RE_1RF0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RD1RA_0LE1LE_1LF0RG_1LB0LF_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_05 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LD_1RE1RF_1RC1LD_0RG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RD_1LE1LF_1LC1RD_0LG0LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LF1LA_1RB0RE_1RA1RG_0LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RF1RA_1LB0LE_1LA1LG_0RA0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3348_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_0RF0RE_1LB1RB_---0RG_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_0LF0LE_1RB1LB_---0LG_1LF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0LD_1RE0LC_1RF0RG_1RA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0RD_1LE0RC_1LF0LG_1LA0LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA0RD_---1LE_1LB0LG_1RG1LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LA0LD_---1RE_1RB0RG_1LG1RG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3348_11 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LE_1LB1RA_1LF1RF_0RG0LA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RE_1RB1LA_1RF1LF_0LG0RA_1RC0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_12 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0LG1LC_0LA0RF_0RB1RE_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0RG1RC_0RA0LF_0LB1LE_0LE1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_13 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0RG1LC_0LA0RF_0RB1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0LG1RC_0RA0LF_0LB1LE_0RA1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_14 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0LE_1LA1RF_1LG1LC_0RG1RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0RE_1RA1LF_1RG1RC_0LG1LB_1LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_15 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RB_---0LE_1LA1LF_0RD0LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LB_---0RE_1RA1RF_0LD0RD_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_1LC0RB_0RG1RF_0LA---_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_1RC0LB_0LG1LF_0RA---_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_17 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_1RF1LA_1RC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_1LF1RA_1LC0RG_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RB_1RC1LE_0LA0LD_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LB_1LC1RE_0RA0RD_1LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_19 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD0LG_1RE1LD_1LF0RD_---1LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RA_1RD0RG_1LE1RD_1RF0LD_---1RG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_20 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LA_1LA0RE_1LC1RA_1LG1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RA_1RA0LE_1RC1LA_1RG1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RF1LG_1RF0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE0RD_1LF1RG_1LF0LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_22 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RE_1LA1LC_1LD0RF_0RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD1LE_1RA1RC_1RD0LF_0LG1LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_23 : ~halts (TM_from_str "1RB0LD_0RC0LC_1RD0RG_1LE1LF_0LA1RD_0RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1LD0LG_1RE1RF_0RA1LD_0LA0RE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3348_24 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LA0RE_1LF1LE_1RC0RF_0RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1RA0LE_1RF1RE_1LC0LF_0LG1RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
