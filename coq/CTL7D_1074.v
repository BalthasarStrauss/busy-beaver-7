(* CTL7D_1074.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1074) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RG_1LC1RC_1LF0LC_0LA1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LG_1RC1LC_1RF0RC_0RA1LA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RF_1LC0LF_---0RC_1RA1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1LF_1RC0RF_---0LC_1LA1RG_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LA_1RA0LC_---0LF_0RA1LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RA_1LA0RC_---0RF_0LA1RG_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LC_1RA0LD_1RC1LF_1LG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RC_1LA0RD_1LC1RF_1RG1RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1074_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LD_1RA0RF_0LA1LA_1LC0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RD_1LA0LF_0RA1RA_1RC0LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1074_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LD_1RA0RG_---0LF_1LB1LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RD_1LA0LG_---0RF_1RB1RF_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_1LE0RF_0LA0LF_0LC0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_1RE0LF_0RA0RF_0RC0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_1RA---_1LF0LF_1RA0LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_1LA---_1RF0RF_1LA0RG_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_08 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LG_1RA0LC_1LC0LF_0RA1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RG_1LA0RC_1RC0RF_0LA1RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RF_1LA1RD_1LD0LA_0RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LF_1RA1LD_1RD0RA_0LA0LG_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1LG_0LA---_0LF0LC_1LG0LC_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1RG_0RA---_0RF0RC_1RG0RC_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1LB0LF_1LG0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1RB0RF_1RG0RG_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1LF0LG_0RC0LE_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1RF0RG_0LC0RE_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1074_13 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA1RA_1LD0LF_0RE1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA1LA_1RD0RF_0LE1RG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA1RF_1LF1LE_0RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA1LF_1RF1RE_0LG0RA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_15 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA1RF_1LF1LE_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA1LF_1RF1RE_1LG0RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_16 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA1RF_1LF1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA1LF_1RF1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_17 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_1LE0RG_0LA0LF_0LC---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_1RE0LG_0RA0RF_0RC---_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1074_18 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_1LE0RG_0LA0LF_0LC---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_1RE0LG_0RA0RF_0RC---_0RG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_19 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_1LE0RG_0LA0LF_0LC---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_1RE0LG_0RA0RF_0RC---_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_20 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RE_0RA1LD_1RC1LF_0LD0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LE_0LA1RD_1LC1RF_0RD0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_21 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD0RG_1LA1RD_0LD1LF_1LE0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD0LG_1RA1LD_0RD1RF_1RE0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_22 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD0RA_1LE1LE_1RF0LD_---0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD0LA_1RE1RE_1LF0RD_---0LG_1RG0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_23 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD0RF_1LA---_1LF0RG_0LA0LD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD0LF_1RA---_1RF0LG_0RA0RD_0LC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1074_24 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LA_1RE1RG_1RF0LC_1LC0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RA_1LE1LG_1LF0RC_1RC0LE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
