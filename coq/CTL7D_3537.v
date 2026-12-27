(* CTL7D_3537.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3537) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_1LB---_1RG0RD_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LA0RE_0LA1RG_---1LE_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1RA0LE_0RA1LG_---1RE_1LD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RC0RD_1RC0LA_0LE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LC0LD_1LC0RA_0RE1RG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1LA---_0RB1LA_1LG0LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0LC_1RA---_0LB1RA_1RG0RE_1RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC1LD_1LC0RB_1RG1LF_0LB---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LC1RD_1RC0LB_1LG1RF_0RB---_1LA0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE0LA_1LA1RE_1LG1RB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1RE0RA_1RA1LE_1RG1LB_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RB1LD_1RB0LC_1RA0RB_1LD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LB1RD_1LB0RC_1LA0LB_1RD1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3537_07 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0LA_1LE0RA_0LB1LE_1LG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD0RA_1RE0LA_0RB1RE_1RG1RA_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LA1LD_---1RB_1RA0LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_0RA1RD_---1LB_1LA0RG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3537_09 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RA_1LA0LE_1LA0LB_0RG0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LA_1RA0RE_1RA0RB_0LG0RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_10 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RB_1LE1LF_1LG0LD_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LB_1RE1RF_1RG0RD_1LA0RF_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD0RG_1LE0RE_0LF0LF_1RA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD0LG_1RE0LE_0RF0RF_1LA0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_1LF0LE_---0RD_1LA0LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LA_1RF0RE_---0LD_1RA0RD_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LE_1RE1RD_1LF0RA_1RE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RE_1LE1LD_1RF0LA_1LE0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RB_1LE1LD_---1LF_0LG1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LB_1RE1RD_---1RF_0RG1LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RA_1LB1LE_---1LC_1LG1LF_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LA_1RB1RE_---1RC_1RG1RF_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_16 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD1RA_1RE1LD_---1LA_1RG1LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0RD1LA_1LE1RD_---1RA_1LG1RF_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_17 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD---_0LE1LE_1RF0LD_0RE0RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD---_0RE1RE_1LF0RD_0LE0LG_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_18 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0LB0RG_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0RB0LG_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_19 : ~halts (TM_from_str "1RB0LG_0LC0LD_---1LA_1RE1LD_1RG0RF_1RA1RD_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RD_---1RA_1LE1RD_1LG0LF_1LA1LD_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_20 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1LD_1RE0LA_1RB1LF_1RB0LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1RD_1LE0RA_1LB1RF_1LB0RD_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_21 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_0RA0LE_0RF1RG_1RD---_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_0LA0RE_0LF1LG_1LD---_1RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_22 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0RF0LE_---1RF_1LA0RB_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_0LF0RE_---1LF_1RA0LB_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_23 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0LE1LF_1LF1LB_0LA0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0RE1RF_1RF1RB_0RA0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3537_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LD_1LE0RB_0RA0LF_1LC1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RD_1RE0LB_0LA0RF_1RC1RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
