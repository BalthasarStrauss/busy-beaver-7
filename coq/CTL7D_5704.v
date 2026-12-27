(* CTL7D_5704.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5704) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LG_1RA0RE_0LF1RD_0RC---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RG_1LA0LE_0RF1LD_0LC---_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LE_1RB1RD_0LG0LF_0RG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RE_1LB1LD_0RG0RF_0LG0RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_02 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LG_1LB1RE_1LF0RE_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_1RD0RG_1RB1LE_1RF0LE_1LD0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5704_03 : ~halts (TM_from_str "1RB1LC_1LC0LG_0RF1LD_1LE0LC_1LB0RD_0RE1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_0LF1RD_1RE0RC_1RB0LD_0LE1LF_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5704_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RB0LD_1LE---_1LF0LE_1LG1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LB0RD_1RE---_1RF0RE_1RG1LG_1RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RB0LD_1RA1LF_0LD0RA_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0LB0RD_1LA1RF_0RD0LA_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RB---_1RG0RE_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RF1RD_0RE0RG_0LB---_1LG0LE_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_07 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0LF_1RE0LA_1LF1RG_0LA0LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0LD0RF_1LE0RA_1RF1LG_0RA0RC_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_08 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0LD_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0RD_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_09 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0LG_1RE1LB_1LF1RD_0RC0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0RG_1LE1RB_1RF1LD_0LC0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_10 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LE_1RG1RA_1LF1LE_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0RE_1LG1LA_1RF1RE_0LG1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_---0LD_1LE1LG_0LF1LA_0RA1RF_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---0RD_1RE1RG_0RF1RA_0LA1LF_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RB1LE_1LF0LG_0RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_0LB1RE_1RF0RG_0LG---_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RB_0RD0LE_1LA0LF_0LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LB_0LD0RE_1RA0RF_0RG1RB_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_14 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RD0LC_0LB0RE_1RF1RG_0RA1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0LD0RC_0RB0LE_1LF1LG_0LA1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5704_15 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RD0LD_1LA0RC_0RB1RF_---0RG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LD0RD_1RA0LC_0LB1LF_---0LG_0RE0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_16 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_1LA1RE_0LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_1LE0RC_1RA1LE_0RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5704_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RF_1RF1LE_1LD0LE_1LE0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LF_1LF1RE_1RD0RE_1RE0LA_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LC0LG_---0LE_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RC0RG_---0RE_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_19 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RC1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LC1LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_20 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RG_---1RE_0LC0LF_0RB1LF_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LG_---1LE_0RC0RF_0LB1RF_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_0LD1RB_1LE0RF_0RB0RG_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA---_0RD1LB_1RE0LF_0LB0LG_0LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD1RB_0RB0LE_0LE0LF_0LC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD1LB_0LB0RE_0RE0RF_0RC0RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_1LA1RD_1LC1LF_0LG0LA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RB_1RA1LD_1RC1RF_0RG0RA_0LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5704_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE0RE_0RD1LF_0LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE0LE_0LD1RF_0RG0RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
