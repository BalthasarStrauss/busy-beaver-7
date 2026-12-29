(* CTL7D_6582.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6582) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_00 : ~halts (TM_from_str "1RB---_0LC1LE_1RF0RD_1LE0LF_0LB0LA_0RG0RC_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LF0LD_1RE0RF_0RB0RA_0LG0LC_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_01 : ~halts (TM_from_str "1RB---_1LB1RC_0RG1RD_0LE0LG_0RA1LF_0LE0LD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LG1LD_0RE0RG_0LA1RF_0RE0RD_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_02 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LB_0RA0RE_1RF1RD_0LB1RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RB_0LA0LE_1LF1LD_0RB1LG_1LD1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_03 : ~halts (TM_from_str "1RB---_1LC1LE_1RE0LD_0LB1LA_0LG0RF_1RC0RB_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LE0RD_0RB1RA_0RG0LF_1LC0LB_0RB1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_04 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_0RE0LB_0LB0RD_1RG0RF_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_0LE0RB_0RB0LD_1LG0LF_0RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1LF0RE_1RA0LD_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1RF0LE_1LA0RD_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_06 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LF_1RE0LB_0LF1RB_0LC1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RF_1LE0RB_0RF1LB_0RC1RF_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_07 : ~halts (TM_from_str "1RB---_1RC1LD_1RD1RE_1LE1LD_0RF0LB_0RG1RF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1LD1LE_1RE1RD_0LF0RB_0LG1LF_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_0LD0RE_0RG1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_0RD0LE_0LG1LG_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_---0RC_1LF0RA_1LB0LF_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_---0LC_1RF0LA_1RB0RF_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1RC0RC_1LF0RA_1LB0LC_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_1LC0LC_1RF0LA_1RB0RC_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RE_0LE1LB_0RA1LF_0LD---_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LE_0RE1RB_0LA1RF_0RD---_0LC0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6582_12 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0RE0RF_0LA0RB_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0LE0LF_0RA0LB_0LD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_13 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1RA---_0LF1LA_0RC1RG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1LA---_0RF1RA_0LC1LG_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_14 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RG_1LB0RF_0LA0LA_1RC---_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RE_1LD0LG_1RB0LF_0RA0RA_1LC---_0RF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_15 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG0RD_1RE0LC_1RF---_1RG0RA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0LG0LD_1LE0RC_1LF---_1LG0LA_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_16 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RG0RD_1RE0RG_1RF---_1RG0RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1LG0LD_1LE0LG_1LF---_1LG0LA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_17 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LC_0RB0RA_1RF1LA_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RC_0LB0LA_1LF1RA_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_18 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RG1LD_1RE0LB_1RF1LE_0LA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LG1RD_1LE0RB_1LF1RE_0RA0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_19 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0RA_0LE0LG_0RA1LD_0RC---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0LA_0RE0RG_0LA1RD_0LC---_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_20 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_21 : ~halts (TM_from_str "1RB0LD_0LC0RG_0LD1RD_0RE0LA_1LF---_1LA0RB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LG_0RD1LD_0LE0RA_1RF---_1RA0LB_1LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6582_22 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0LA_0LE---_1RF1LE_1RA1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0RA_0RE---_1LF1RE_1LA1LG_1LF0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_0LE0RG_1RF0LD_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_0RE0LG_1LF0RD_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6582_24 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1RD_1RE0LG_1LF0RC_0LC0LA_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1LD_1LE0RG_1RF0LC_0RC0RA_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
