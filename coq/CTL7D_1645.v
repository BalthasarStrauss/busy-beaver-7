(* CTL7D_1645.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1645) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0RG_1LF0LE_0RA0LC_0LE0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0LG_1RF0RE_0LA0RC_0RE0LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_01 : ~halts (TM_from_str "1RB0RD_0LC0LE_0RF0LD_0LE0RA_1RC1LG_1RD---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RE_0LF0RD_0RE0LA_1LC1RG_1LD---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_02 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LA1LB_1RE1RG_---0RF_1LC1RF_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LD_1RA1RB_1LE1LG_---0LF_1RC1LF_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_03 : ~halts (TM_from_str "1RB0RD_0LC1LD_0RB1LC_1RE0LE_1RG1LF_---0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_0LB1RC_1LE0RE_1LG1RF_---0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_04 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LE1LD_1LB0RA_1LA0LF_0LG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LE_0RE1RD_1RB0LA_1RA0RF_0RG1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_05 : ~halts (TM_from_str "1RB0RD_0RC0LB_1RD1LG_1LE1RA_1LB1LF_0LE0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RB_1LD1RG_1RE1LA_1RB1RF_0RE0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_06 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LG_0LE0RE_1RF0LC_0RA---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RG_0RE0LE_1LF0RC_0LA---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_07 : ~halts (TM_from_str "1RB0RD_1LC---_1LG1LD_1RA0RE_1RF1RC_0LC0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RG1RD_1LA0LE_1LF1LC_0RC0LA_0RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_08 : ~halts (TM_from_str "1RB0RD_1LC---_1RA1LC_1LE1LD_1RG0LF_1LD0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LA1RC_1RE1RD_1LG0RF_1RD0RE_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LB_1RA0RE_0LG0RF_1RD1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA1RB_1LA0LE_0RG0LF_1LD1LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1645_10 : ~halts (TM_from_str "1RB0RD_1LC0LC_1RA0LB_1RE0LG_1LF0RE_0RF0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_1LA0RB_1LE0RG_1RF0LE_0LF0LB_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_11 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LD0LD_1RA0LC_1RG1RF_0RE---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1RD0RD_1LA0RC_1LG1LF_0LE---_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD1LB_0LE0LC_1RA0LG_1RB0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD1RB_0RE0RC_1LA0RG_1LB0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RE0LD_1LB0LA_1LF1RE_---0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LE0RD_1RB0RA_1RF1LE_---0LG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LD_0RE1RB_1RG1LB_1LE0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RD_0LE1LB_1LG1RB_1RE0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_15 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RA0LD_0LE0RG_1LF1LF_0LC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LA0RD_0RE0LG_1RF1RF_0RC0RE_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_16 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD0LB_1RA1LA_0RF0RG_---1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD0RB_1LA1RA_0LF0LG_---1RG_1RB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_17 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LD0LB_1RA1LA_1LB1RF_0RG0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RD0RB_1LA1RA_1RB1LF_0LG0LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_18 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LC_1RA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_19 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LB_1RE0RE_1LF1RF_0RC0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1LA0RB_1LE0LE_1RF1LF_0LC0RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_20 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RA0LB_1RA0RE_1RF0LB_1LG1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LA0RB_1LA0LE_1LF0RB_1RG1RF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_21 : ~halts (TM_from_str "1RB0RD_1LC1LB_1LF1RD_---1RE_1RC0LB_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1RF1LD_---1LE_1LC0RB_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_22 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LD_1RE0LA_1RF0RG_0RC0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA0RD_1LE0RA_1LF0LG_0LC0RB_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_23 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_1RB1LE_1RA0LC_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_1LB1RE_1LA0RC_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1645_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LG0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
