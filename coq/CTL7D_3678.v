(* CTL7D_3678.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3678) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_00 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RF0RD_0LB0LE_1LD0RE_1LA0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LF0LD_0RB0RE_1RD0LE_1RA0LC_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LG1LD_1LE0RC_1RF0LC_---0RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RG1RD_1RE0LC_1LF0RC_---0LA_1LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LE1LD_0LB---_1LF0RB_1LA0RC_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0RE1RD_0RB---_1RF0LB_1RA0LC_0RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RE0LA_---0RF_1LD1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1LE0RA_---0LF_1RD1RG_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_04 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0RD_1RA1LD_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0LD_1LA1RD_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3678_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RE0LD_0LB---_0RG1LF_1RB1LA_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LE0RD_0RB---_0LG1RF_1LB1RA_1RF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_06 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1LG_1LE1RD_1LF0LC_1RC0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD1RG_1RE1LD_1RF0RC_1LC0LE_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_0RA1LC_0LG0RF_0RB1RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_0LA1RC_0RG0LF_0LB1LE_1LB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_08 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0LB_0LA0RD_1LG1LF_---0LA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0RB_0RA0LD_1RG1RF_---0RA_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0LG_1LE0RC_0LB1LA_---0LA_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0RG_1RE0LC_0RB1RA_---0RA_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_10 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1LB_1RG0LC_1RF0RA_---0RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1RB_1LG0RC_1LF0LA_---0LG_1RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1LC_1LF0LE_1LA0LC_0LG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1RC_1RF0RE_1RA0RC_0RG1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_12 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RF_1RB0LA_0LA1LE_0RG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LF_1LB0RA_0RA1RE_0LG1RD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_13 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RG_1RB0RA_0LE0RF_0LG---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1LG_1LB0LA_0RE0LF_0RG---_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_14 : ~halts (TM_from_str "1RB1LE_1RC0RE_0RD1RD_1LB1RF_1RG1LD_0RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_0LD1LD_1RB1LF_1LG1RD_0LA0RA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_15 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LB_1RG0RA_0LC---_1RE0LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1RB_1LG0LA_0RC---_1LE0RE_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_16 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD---_0LA1LA_1RF0RF_1LE0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD---_0RA1RA_1LF0LF_1RE0RD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_17 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_18 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LB1RD_1RG0RA_0LF1RE_0RG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RB1LD_1LG0LA_0RF1LE_0LG0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_19 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_0RF1LE_1LG0LF_1LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_0LF1RE_1RG0RF_1RB0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_20 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0LA_1LA0RC_0LG1LF_0LD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1LD0RA_1RA0LC_0RG1RF_0RD0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD---_1RE1RG_1RF0RB_1LG1LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD---_1LE1LG_1LF0LB_1RG1RD_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_22 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RA_1RA0LA_1RF1RG_1LG0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LA_1LA0RA_1LF1LG_1RG0LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_23 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RA_0RA1LE_---1LF_1LC0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD1LA_0LA1RE_---1RF_1RC0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3678_24 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RD0LD_1RE1LG_1LA0LB_1LA1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LD0RD_1LE1RG_1RA0RB_1RA1RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
