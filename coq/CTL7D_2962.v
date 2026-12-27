(* CTL7D_2962.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2962) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_00 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0RE_1LB---_0LA1LE_0RG0LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0LE_1RB---_0RA1RE_0LG0RG_1RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_01 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RA_0LE1LE_0LA1LB_1RG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD1LA_0RE1RE_0RA1RB_1LG0RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_02 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD0RC_1LE---_1LD0RF_1LA1LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD0LC_1RE---_1RD0LF_1RA1RF_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LD1RD_0RB1LE_1LA0LC_1LE1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1RD1LD_0LB1RE_1RA0RC_1RE1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_04 : ~halts (TM_from_str "1RB0LF_1LC---_1LG0RD_0RG0RE_0RF0RA_0LC1RC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RG0LD_0LG0LE_0LF0LA_0RC1LC_1RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1RD_1RA1RE_1LF0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1LD_1LA1LE_1RF0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1RD_0RG1RC_---0LA_1LA1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1LD_0LG1LC_---0RA_1RA1RC_1RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF0RD_1LC1RE_1RC0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF0LD_1RC1LE_1LC0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0RG_1RA---_0LD0LA_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0LG_1LA---_0RD0RA_1LG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_1LB---_1RG0RD_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1RF0RA_0LC1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1LF0LA_0RC1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LB_0LB1RA_1RA---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LA---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LB1RA_1RA---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LB1RB_1RD0RD_0LC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RB1LB_1LD0LD_0RC1RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LC_1RE0LB_1LA1RD_1RF1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RC_1LE0RB_1RA1LD_1LF1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_15 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD0LB_0RE1RD_1LF1RE_1LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD0RB_0LE1LD_1RF1LE_1RC0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_16 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RE_1LE0LC_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LE_1RE0RC_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_17 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RG_1LE1LG_1LB1LF_1LD1LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LG_1RE1RG_1RB1RF_1RD1RF_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2962_18 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_1RD1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_1LD1LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_19 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_0LE0RG_1LB1LE_0LB1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LA_0RE0LG_1RB1RE_0RB1RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LD_1LE0LF_---1LA_1LA1LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RD_1RE0RF_---1RA_1RA1RG_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RE_1LE0RG_1LF1RB_0LA1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LE_1RE0LG_1RF1LB_0RA1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LE_1RE1RD_1LF0RA_1RE0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0RE_1LE1LD_1RF0LA_1LE0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_0RE1LD_0LG1LA_0LB0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_0LE1RD_0RG1RA_0RB0RE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2962_24 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_1LE1RB_0LF1LF_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD0LG_1RE1LB_0RF1RF_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
