(* CTL7D_1276.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1276) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1276_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RF1LC_0RB0LE_0RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LE_1LF1RC_0LB0RE_0LG0LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LC1LA_1RE0LF_---0RD_1RA1LF_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RC1RA_1LE0RF_---0LD_1LA1RF_1LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RE_1LB1LA_1RA1RF_1RC1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0LE_1RB1RA_1LA1LF_1LC1RF_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_03 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0RE_1RB0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0LE_1LB0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1RB_0LF0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1LB_0RF0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LG1RE_1LB0LF_---1LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RG1LE_1RB0RF_---1RG_0LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_06 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0RB_1LG0LE_1LF0LF_0RC1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0RA0LB_1RG0RE_1RF0RF_0LC1RE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1276_07 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA0RD_0RG1LE_1RF1LF_0LA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RA0LD_0LG1RE_1LF1RF_0RA0RE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_08 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RD_0RE0LE_1LC0LF_1RD0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LD_0LE0RE_1RC0RF_1LD0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LD_1LA0LA_0RG1RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RD_1RA0RA_0LG1LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_1RE1LE_0RG1LF_0RB1LA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD---_1LE1RE_0LG1RF_0LB1RA_0LA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_11 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA1RG_1LA0LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA1LG_1RA0RD_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_12 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RA_1LA1LE_0LF1LG_1LD0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0LA_1RA1RE_0RF1RG_1RD0LE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RA1LD_1LE1LG_0LC0LA_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1LA1RD_1RE1RG_0RC0RA_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_14 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1LD_0RA---_0LF0RB_1LB0RF_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1RA1RD_0LA---_0RF0LB_1RB0LF_0LE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_15 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LD0LE_1LF0RF_0LA0RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RD0RE_1RF0LF_0RA0LG_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1276_16 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RC_1LA0RF_0LA0LE_---0RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LC_1RA0LF_0RA0RE_---0LG_1LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1276_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_0RD1LC_1RE0LA_1LA0RG_1RD1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0LD1RC_1LE0RA_1RA0LG_1LD1LB_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_18 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RF_1LA1LD_0LD0LG_0LA1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LF_1RA1RD_0RD0RG_0RA1RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_19 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RF_0LA0LB_1RD0RF_1RG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LF_0RA0RB_1LD0LF_1LG1LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_20 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1LC_1LA0LF_1LF0LG_---1RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1RC_1RA0RF_1RF0RG_---1LB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_21 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LD0LF_0LG0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RD0RF_0RG0RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_22 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA0LE_0LA0RD_---0RG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA0RE_0RA0LD_---0LG_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_23 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_1LA1LA_0LD0LF_1LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_1RA1RA_0RD0RF_1RG0RA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1276_24 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RE0LD_1LA---_1LF0RC_1LG0LC_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0LE0RD_1RA---_1RF0LC_1RG0RC_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
