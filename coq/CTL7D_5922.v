(* CTL7D_5922.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5922) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_00 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_1RB0LA_0LD0LF_0RB1LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_1LB0RA_0RD0RF_0LB1RG_1RD1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LE_1LA1LF_0RF1RE_1LG0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0RE_1RA1RF_0LF1LE_1RG0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_02 : ~halts (TM_from_str "1RB1LF_0RC1LA_0RD0RF_1LE---_0LE1RA_1LG0RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_0LD0LF_1RE---_0RE1LA_1RG0LC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_0RD0LA_1LA1RD_1LC0LC_0LG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_0LD0RA_1RA1LD_1RC0RC_0RG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_04 : ~halts (TM_from_str "1RB1LF_0RC1RC_0RD---_1LE1LA_0LD1RF_0RB0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_0LD---_1RE1RA_0RD1LF_0LB0LG_1RD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0RB_1LE1RC_0LG0LA_1LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1LD0LB_1RE1LC_0RG0RA_1RB0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_1LB0LA_0RC0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LG_0LC0RA_0LC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RG_0RC0LA_0RC0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_08 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LG1LA_1RE0RE_0LA1RD_1RF0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RG1RA_1LE0LE_0RA1LD_1LF0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_09 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE0LD_0RD1RE_1LA0RF_0LG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0LE0RD_0LD1LE_1RA0LF_0RG0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LA_1LE0LG_1LC---_1LD1LA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RA_1RE0RG_1RC---_1RD1RA_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_11 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0LA_1RE0RC_1LA0RC_0LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0RA_1LE0LC_1RA0LC_0RG1RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RC_0LA1LE_0LA1LB_---1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LC_0RA1RE_0RA1RB_---1RG_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5922_13 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RC_0LA1LE_0LA0LB_---0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD0LC_0RA1RE_0RA0RB_---0RG_0RA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LD1LB_0RD0RA_0RF1LF_0LB1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RD1RB_0LD0LA_0LF1RF_0RB1LA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_15 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RF_1RE1LD_1RC0LD_1RB0RA_1LF0LC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_16 : ~halts (TM_from_str "1RB1LG_0LC1RF_0LD1LC_1RE0RD_0RE0RF_1LA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0RD1RC_1LE0LD_0LE0LF_1RA1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_17 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0LA_1LE1RD_0LF0RF_1LC1LF_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0RA_1RE1LD_0RF0LF_1RC1RF_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_18 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RD_1RE0RF_1LF0RD_0RB0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LD_1LE0LF_1RF0LD_0LB0RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_19 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RC_1LE0RE_0LA0LF_1LB0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LC_1RE0LE_0RA0RF_1RB0RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_20 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RE_0LE0LA_1LF0LD_0RF0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LE_0RE0RA_1RF0RD_0LF0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_21 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1LF_0RC1LE_---0LA_1LA0RE_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1RF_0LC1RE_---0RA_1RA0LE_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_22 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1LE1RD_0RD1LF_1LA1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RE_1RE1LD_0LD1RF_1RA1RC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_23 : ~halts (TM_from_str "1RB1RA_0RC---_1LC0RD_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RC0LD_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5922_24 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD---_1LB1RD_0LF1LG_0RB0RC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD---_1RB1LD_0RF1RG_0LB0LC_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
