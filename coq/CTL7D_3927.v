(* CTL7D_3927.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3927) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_00 : ~halts (TM_from_str "1RB1LF_1LC---_1RE0LD_1LC1RG_0RF0RC_1LG0LC_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LE0RD_1RC1LG_0LF0LC_1RG0RC_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_01 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LD1LB_---1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RD1RB_---1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_02 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_03 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RD0LB_0LE0RC_---1RF_1RA1LD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1LD0RB_0RE0LC_---1LF_1LA1RD_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1LB_1RA0LG_0LD1RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1RB_1LA0RG_0RD1LB_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_1LA---_1LA1RE_0LA1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_1RA---_1RA1LE_0RA1RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_0LE1LB_0RA1RF_0LC1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RC_0RE1RB_0LA1LF_0RC1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_07 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD1RC_0RE1RE_0LE1RF_1LA0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0LD1LC_0LE1LE_0RE1LF_1RA0RA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_08 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RA0LA_1LF0RF_0RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LA0RA_1RF0LF_0LG0LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_0RE0LC_1RA0LA_---0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_0LE0RC_1LA0RA_---0RE_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_10 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD1LB_1RE0LC_---1RA_0LF0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD1RB_1LE0RC_---1LA_0RF0LG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0LA_0RA0RE_0LG0LA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0RA_0LA0LE_0RG0RA_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3927_12 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0LF_1LE0RF_---1LB_0RG1RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0RF_1RE0LF_---1RB_0LG1LF_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD1LE_0LA1LD_1LA0RA_1RE1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD1RE_0RA1RD_1RA0LA_1LE1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3927_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RF_1LE---_1RG1LA_1LE0LA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD1LF_1RE---_1LG1RA_1RE0RA_1RE1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_15 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0LE_1LB0RC_1RC0LA_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD0RE_1RB0LC_1LC0RA_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_16 : ~halts (TM_from_str "1RB1LF_1RC1LC_1RD0LA_1RE0RC_1LC1LB_0LG1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1LD0RA_1LE0LC_1RC1RB_0RG1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_17 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1RE1RG_1RF0LB_1LE0RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD---_1LE1LG_1LF0RB_1RE0LA_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_18 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LF0LE_0RC1RC_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RF0RE_0LC1LC_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_19 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD1RD_1LE0RE_0LB0LA_0LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD1LD_1RE0LE_0RB0RA_0RC1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0LD_1RE0RC_0LA1RA_0LE1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0RD_1LE0LC_0RA1LA_0RE1RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_21 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD0LD_1RE0LC_0RF0RG_1LC---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RD0RD_1LE0RC_0LF0LG_1RC---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_22 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LC1LA_1RE0RE_1LB1RF_0RD0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1RC1RA_1LE0LE_1RB1LF_0LD0RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3927_23 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD1RA_1LE0RF_0LA0LD_0LE---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD1LA_1RE0LF_0RA0RD_0RE---_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3927_24 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD1RD_1RE1LD_---1RF_1LA1RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD1LD_1LE1RD_---1LF_1RA1LB_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
