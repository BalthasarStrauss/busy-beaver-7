(* CTL7D_3105.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3105) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LB_1RE1RA_1LF1LE_0LD0LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RB_1LE1LA_1RF1RE_0RD0RG_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_01 : ~halts (TM_from_str "1RB---_1RC1LB_0RD1RF_1LE1RG_1LB0RG_1RA0LF_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD1LF_1RE1LG_1RB0LG_1LA0RF_1LC1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_02 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_03 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RF0LE_0RC0LD_1RG0RF_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_1LF0RE_0LC0RD_1LG0LF_0RG0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_04 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_0RF0LE_1RB0LD_1LE0LE_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_0LF0RE_1LB0RD_1RE0RE_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_05 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1LC_1RE0LG_1RF0LF_1RG0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD1RC_1LE0RG_1LF0RF_1LG0RE_1RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_06 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LD_1RE0LC_0LD0RF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RD_1LE0RC_0RD0LF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_07 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RG0LD_1RE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LG0RD_1LE0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_08 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RC_1RE0LF_1LD1RG_0LB0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LC_1LE0RF_1RD1LG_0RB0RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_0LE1LD_1RA0LC_1RC1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_0RE1RD_1LA0RC_1LC1LE_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LA0LE_1LB0LF_0LB0LC_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RA0RE_1RB0RF_0RB0RC_1RE0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_11 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD---_1LE0RA_0LF1LD_0LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0LC_1LD---_1RE0LA_0RF1RD_0RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_12 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LF1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RF1LD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3105_13 : ~halts (TM_from_str "1RB0LA_0LC1LE_1LG0RD_1LA0RC_---0LF_0RB0LE_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RE_1RG0LD_1RA0LC_---0RF_0LB0RE_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_14 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD0RA_1RE---_1LB1RG_0LB1RE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD0LA_1LE---_1RB1LG_0RB1LE_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_15 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0LD_1RE1LD_0RF1LC_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0RD_1LE1RD_0LF1RC_0LG1RF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_16 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RG_0LE1LA_1RF1LF_1RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LG_0RE1RA_1LF1RF_1LC0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_17 : ~halts (TM_from_str "1RB0LA_0RC1LE_1RD0LA_1LB0RF_0LB0LE_1RC0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1LD0RA_1RB0LF_0RB0RE_1LC0LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_18 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0RE_0LC0RG_1RF---_1LG1RC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD0LE_0RC0LG_1LF---_1RG1LC_0RF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_19 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RD1LA_1LB1RE_0LE0RF_1RD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_0LD1RA_1RB1LE_0RE0LF_1LD0LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_20 : ~halts (TM_from_str "1RB0LA_1LC0LD_0RD0LB_1LB1LE_1RF1RG_0LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0LD0RB_1RB1RE_1LF1LG_0RA0LE_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_21 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RE1LD_1RB0LG_1RF1RB_1RA---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LE1RD_1LB0RG_1LF1LB_1LA---_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3105_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD1LC_0RA1RG_---1LF_0RD1RD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD1RC_0LA1LG_---1RF_0LD1LD_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3105_23 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB1LD_0LE0LE_1RC1RF_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB1RD_0RE0RE_1LC1LF_1LA0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3105_24 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB1LD_1LA0LE_1RC1RF_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB1RD_1RA0RE_1LC1LF_1LA0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
