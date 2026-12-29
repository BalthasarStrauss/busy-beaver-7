(* CTL7D_6276.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6276) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_00 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD---_0LD1RA_0RB1LF_0LG0LB_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD---_0RD1LA_0LB1RF_0RG0RB_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_01 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_0RC0LE_0RD0LD_0LG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD0LF_0LC0RE_0LD0RD_0RG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6276_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LA_0RB0LE_0LF0LD_0RA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RA_0LB0RE_0RF0RD_0LA0RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_03 : ~halts (TM_from_str "1RB0RB_0RC0RG_0RD1LF_1LE---_0LE1RA_1LF0RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_0LD1RF_1RE---_0RE1LA_1RF0LA_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_04 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0RB_0LE0RA_1LD1LF_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0LB_0RE0LA_1RD1RF_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_05 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1RA0LC_0RC1RB_0LG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1LA0RC_0LC1LB_0RG0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RB_1LE0LE_1LF0LD_0RA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LB_1RE0RE_1RF0RD_0LA1LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_07 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD0RC_0RE0LG_1LF---_0LF0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_0LD0LC_0LE0RG_1RF---_0RF0LA_1RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6276_08 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD0RG_1LE0LD_0RB0LF_1LF1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1LD0LG_1RE0RD_0LB0RF_1RF1RA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_09 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LC1RA_0RE0RG_0RB1LA_---1LD_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RC1LA_0LE0LG_0LB1RA_---1RD_0LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_10 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA1RB_1RE1LE_1LA1LF_---1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA1LB_1LE1RE_1RA1RF_---1RG_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_11 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD1RA_0RA1LF_0LF1RD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD1LA_0LA1RF_0RF1LD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0RD_0LE1LD_1LF1LG_1RA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA0LD_0RE1RD_1RF1RG_1LA1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_1RA---_0RB0RE_1LG0RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF1RD_1LA---_0LB0LE_1RG0LD_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_1RA---_0RB1LE_1LG0RD_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF1RD_1LA---_0LB1RE_1RG0LD_0RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_15 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD0RB_0RA0LE_1LG1LF_0LC---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD0LB_0LA0RE_1RG1RF_0RC---_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_16 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LG1LD_0RD0LE_1LF---_1RA0LB_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1RG1RD_0LD0RE_1RF---_1LA0RB_0RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_17 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE1LG_1RB1LB_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE1RG_1LB1RB_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6276_18 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0LA_0LF1LE_0LE0RA_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0RA_0RF1RE_0RE0LA_1RA1RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6276_19 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LF_0RB0LE_0LF0LD_0RA1LA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RF_0LB0RE_0RF0RD_0LA1RA_0RA1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_20 : ~halts (TM_from_str "1RB1LA_1LC0RC_0LF1RD_0RB1RE_1RD0LG_---0LA_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0RF1LD_0LB1LE_1LD0RG_---0RA_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_21 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD0LC_1RE---_0RA0LF_0RB1LF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD0RC_1LE---_0LA0RF_0LB1RF_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_22 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1LE1RG_1LF0LE_0LA1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1RE1LG_1RF0RE_0RA1RC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_23 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA0LD_1LB1LF_0LD1RA_0LG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA0RD_1RB1RF_0RD1LA_0RG---_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6276_24 : ~halts (TM_from_str "1RB1LC_0LB1RC_1RD0LE_0RE1LG_0RF0RD_1LB---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_1LD0RE_0LE1RG_0LF0LD_1RB---_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
