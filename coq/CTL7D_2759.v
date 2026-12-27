(* CTL7D_2759.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2759) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RA_0RA---_0LF0LG_1LG1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LA_0LA---_0RF0RG_1RG1RD_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RG_0LE---_1RF0LA_0LF1RC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1LG_0RE---_1LF0RA_0RF1LC_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1RB_1LE1RG_0LA1LD_1LD0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_0RD1LB_1RE1LG_0RA1RD_1RD0LD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RE_1LA0LC_0RD0LG_0RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0LE_1RA0RC_0LD0RG_0LA0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LG_1LE1RB_1RB0LC_0RF1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RG_1RE1LB_1LB0RC_0LF1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LA1LG_0LA0LE_---1RC_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RA1RG_0RA0RE_---1LC_1RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_06 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA0RE_0LA0RF_1RG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA0LE_0RA0LF_1LG0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RE_0LA0LF_1RD0LC_0LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LE_0RA0RF_1LD0RC_0RB1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2759_08 : ~halts (TM_from_str "1RB1LE_1LB0RC_0LC1RD_1LA0RD_0LA1LF_0LG---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0RC1LD_1RA0LD_0RA1RF_0RG---_0LD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_09 : ~halts (TM_from_str "1RB1LE_1LB0RC_0LD1LC_1RE1LD_0RF1LB_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_0RD1RC_1LE1RD_0LF1RB_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_10 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD1LG_1LA0LE_1RC0RF_1RC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1LD1RG_1RA0RE_1LC0LF_1LC0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF0LG_0LA0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF0RG_0RA0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RA0LD_1RE1LD_0RF1LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LA0RD_1LE1RD_0LF1RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_13 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LA0LD_1LE0LG_1RF1LA_1LF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RA0RD_1RE0RG_1LF1RA_1RF1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_14 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LF0LD_1LE0LG_0RF1LA_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RF0RD_1RE0RG_0LF1RA_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LE1LD_0LE---_1LA0LB_1RG1RB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RE1RD_0RE---_1RA0RB_1LG1LB_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_16 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LC0LD_1RE1LA_1RF1RC_---1RB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RC0RD_1LE1RA_1LF1LC_---1LB_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_17 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD1LC_0LE0RA_0LF0LE_1RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RD1RC_0RE0LA_0RF0RE_1LF0LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_18 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD1RC_1LA1RD_---1LF_0LG0LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD1LC_1RA1LD_---1RF_0RG0RA_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_19 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LC0LD_1RE1LD_0RF1LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RC0RD_1LE1RD_0LF1RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_20 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LG1LD_1LE---_1RF1LB_0RA0RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1RG1RD_1RE---_1LF1RB_0LA0LB_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2759_21 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RE1LD_0LB1LA_1LF0RF_0RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LE1RD_0RB1RA_1RF0LF_0LG0RA_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_22 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0LC_0RG1LA_0LF1LG_0LD---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0RC_0LG1RA_0RF1RG_0RD---_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_23 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD---_1LA0LE_0LF0RF_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD---_1RA0RE_0RF0LF_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2759_24 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RF_1RA0LE_0LA0LD_0RD---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0LF_1LA0RE_0RA0RD_0LD---_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
