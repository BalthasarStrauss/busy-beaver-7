(* CTL7D_2582.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2582) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD0RA_1LE0LD_1RC0LD_1RG---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD0LA_1RE0RD_1LC0RD_1LG---_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_01 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD---_1RE0RF_1LB0RG_0LA0LF_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD---_1LE0LF_1RB0LG_0RA0RF_0RG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LB1LB_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0RB1RB_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_03 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE1LG_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE1RG_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_04 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0LF_1RE1LB_1LC1RB_1LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD0RF_1LE1RB_1RC1LB_1RC0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_05 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1RA1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1LA1RC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RA_0RE---_1LF1LA_1LE0LA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD1LA_0LE---_1RF1RA_1RE0RA_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_07 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB0RB_1RA0LA_0RD0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB0LB_1LA0RA_0LD0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_08 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LF0LD_0LE0RB_1RA0LA_0LE0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1RF0RD_0RE0LB_1LA0RA_0RE0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2582_09 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE1LD_1LA0LE_1LD1LF_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE1RD_1RA0RE_1RD1RF_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LA1LD_1RE0LC_1RA0LD_0LD1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RA1RD_1LE0RC_1LA0RD_0RD1LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_11 : ~halts (TM_from_str "1RB1LG_1LC0RG_---0LD_1RE0LE_1RF1LC_1LA0LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_---0RD_1LE0RE_1LF1RC_1RA0RB_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RD0LC_1LE0RB_0RD0LF_0LB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LD0RC_1RE0LB_0LD0RF_0RB0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE1RD_---0RB_1RG1LF_0LE0LA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE1LD_---0LB_1LG1RF_0RE0RA_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_14 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LA1LA_0RF1LE_1RF0LC_---0RC_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RA1RA_0LF1RE_1LF0RC_---0LC_0LD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_15 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD1LC_1RE0LA_0RF0RB_---1RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD1RC_1LE0RA_0LF0LB_---1LA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_16 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_1RE0LA_---1RB_1LC0RC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LE1RD_1LE0RA_---1LB_1RC0LC_0RF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_17 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RE_0LA0LE_1LD1RF_0RC0RF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LE_0RA0RE_1RD1LF_0LC0LF_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_18 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RE_1LA1LC_0RB0LC_1RE1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LE_1RA1RC_0LB0RC_1LE1RB_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_19 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1RA_0RE---_1LE0LF_1RG0LB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1LA_0LE---_1RE0RF_1LG0RB_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_20 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0LF_1LE1LE_0LA0LB_0LF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0RF_1RE1RE_0RA0RB_0RF0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2582_21 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD1LE_1LA1LD_1LF0RA_0LB0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD1RE_1RA1RD_1RF0LA_0RB0LB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_22 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0RF_1RA1LE_0LD1LB_---0LC_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0LF_1LA1RE_0RD1RB_---0RC_0LD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_23 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1RF0LC_0RC1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1LE_1LF0RC_0LC1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2582_24 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD1RB_1RE0LE_0LF0RD_---1LA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD1LB_1LE0RE_0RF0LD_---1RA_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
