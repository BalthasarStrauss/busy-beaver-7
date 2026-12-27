(* CTL7D_5476.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5476) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5476_00 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RE1LD_1LA0LD_1RF---_1RG1LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LE1RD_1RA0RD_1LF---_1LG1RG_1RD0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LG1LD_0RB0LG_0RC1RF_1RA---_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RG1RD_0LB0RG_0LC1LF_1LA---_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_02 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RB0LD_0RE1LB_0RA1RG_1RE0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1LB0RD_0LE1RB_0LA1LG_1LE0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_03 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RA0LD_0RE1LF_1LB1RG_1LE0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LA0RD_0LE1RF_1RB1LG_1RE0RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_04 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_1RE1LF_0RA---_0LB0LC_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0RG0RD_1LE1RF_0LA---_0RB0RC_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_05 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0RG_0LE---_1LE1LF_1LE0LA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0LG_0RE---_1RE1RF_1RE0RA_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_06 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0RG1LE_1RA0LE_---0RD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_0LG1RE_1LA0RE_---0LD_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_07 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF1LD_0LE1LG_1RA---_0LC1RA_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RF1RD_0RE1RG_1LA---_0RC1LA_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_08 : ~halts (TM_from_str "1RB1RB_1LC1RA_0LE0RD_0LG0RB_1LF---_0RG1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_0RE0LD_0RG0LB_1RF---_0LG1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_09 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_1LD0LE_0RE1LB_1RD1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_1RD0RE_0LE1RB_1LD1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_10 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0RA_1LE1RD_1LG1LF_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0LA_1RE1LD_1RG1RF_1LG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_11 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD1RA_1LD0LE_1LF0LF_1RC1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0LD1LA_1RD0RE_1RF0RF_1LC1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_12 : ~halts (TM_from_str "1RB1RC_0RC1LD_0RD1RA_1LD0LE_1LF0LG_1RC---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RD_0LD1LA_1RD0RE_1RF0RG_1LC---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_13 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD1RA_1LB---_1LE0LF_1LG0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1LD1LA_1RB---_1RE0RF_1RG0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1LB_0LE1LD_0RF1RC_0RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1RB_0RE1RD_0LF1LC_0LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_15 : ~halts (TM_from_str "1RB1RD_0LC0RC_0RA0RD_1LE1RD_1LF1LG_0RA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_0LA0LD_1RE1LD_1RF1RG_0LA---_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5476_16 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RG1LD_1RA0LE_1RA0LF_0LD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LG1RD_1LA0RE_1LA0RF_0RD0RC_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_17 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_1RD0RF_0RB0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_1LD0LF_0LB0LG_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_18 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LG1RA_1LE0RD_1LF0RF_0LD0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RG1LA_1RE0LD_1RF0LF_0RD0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_19 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_1LE---_0LE0RF_0RF0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_1RE---_0RE0LF_0LF0LG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_20 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LC1RA_1LE0RD_1LF0RF_0LD0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RC1LA_1RE0LD_1RF0LF_0RD0LB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_21 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RD1LB_1RB0RE_---1RF_0LF1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0LD1RB_1LB0LE_---1LF_0RF1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_22 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LA0RA_1LB0RF_1RF0LG_1LD0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1RA0LA_1RB0LF_1LF0RG_1RD0LD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_23 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LC1RA_1LE---_0RG0RF_0LG0RE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_0RC1LA_1RE---_0LG0LF_0RG0LE_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5476_24 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RA1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LA1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
