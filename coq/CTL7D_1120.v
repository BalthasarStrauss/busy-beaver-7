(* CTL7D_1120.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1120) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LG0RD_1LC1RE_1LF1RB_---1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RG0LD_1RC1LE_1RF1LB_---1RC_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1120_01 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RA1LD_0RA1RF_0LC1RG_0RE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LA1RD_0LA1LF_0RC1LG_0LE0RC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RB1LC_0RA1RA_---0LF_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LB1RC_0LA1LA_---0RF_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_03 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE1LA_0RF1RA_1RF0LE_0LC1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LE1RA_0LF1LA_1LF0RE_0RC1LG_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_04 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RE1LA_0RF1RA_1RF0LE_0LC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LE1RA_0LF1LA_1LF0RE_0RC1LG_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_05 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LA0LD_0RA0LC_1RA0RF_---0RG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RA0RD_0LA0RC_1LA0LF_---0LG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_06 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LD1LC_1RA1LA_1RF0RC_1RG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RD1RC_1LA1RA_1LF0LC_1LG0RF_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_07 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RA0LD_1LC1LF_1RC---_0RF1RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LA0RD_1RC1RF_1LC---_0LF1LG_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_08 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RA0LD_1LC1LF_1RC---_0RG1LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LA0RD_1RC1RF_1LC---_0LG1RC_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_09 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RB0LD_0LC1LE_1RF1LA_0RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0LB0RD_0RC1RE_1LF1RA_0LG0LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_10 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LA1LD_0RB---_0LF1LE_1RD0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RA1RD_0LB---_0RF1RE_1LD0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1120_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LC_1RA0LD_1RF0LE_0RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD0RC_1LA0RD_1LF0RE_0LG---_1RC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LB_1LE0LG_1RF0LB_0LF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1RB_1RE0RG_1LF0RB_0RF0LA_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_13 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LB_1LE1LG_1RF0LB_0LF0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1RB_1RE1RG_1LF0RB_0RF0LA_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_14 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD1LB_1LE1LG_1RF0LB_0RD0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RD1RB_1RE1RG_1LF0RB_0LD0LA_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_15 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LF0LD_1LA0LG_0RF1LA_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RF0RD_1RA0RG_0LF1RA_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_16 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LF0LD_1LA0LG_0RF1LE_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RF0RD_1RA0RG_0LF1RE_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_17 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LG1LD_0LE---_1RF0LF_1LA0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RG1RD_0RE---_1LF0RF_1RA0LG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_18 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_0RD1LC_1RF0LC_1LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_0LD1RC_1LF0RC_1RG0LB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_19 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1RE1LC_1RF0LC_1LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA0RD_1LE1RC_1LF0RC_1RG0LB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_20 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA1LD_0RB1LG_0LF1LE_1RD0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1LA1RD_0LB1RG_0RF1RE_1LD0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_21 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD0LD_1LE0LG_1RF0LE_1LC0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RD0RD_1RE0RG_1LF0RE_1RC0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_22 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD0LD_1LE0LG_1RF0LE_1LC0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RD0RD_1RE0RG_1LF0RE_1RC0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_23 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD0LD_1LE1LG_1RF0LE_1LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RD0RD_1RE1RG_1LF0RE_1RC0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1120_24 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RC0LD_1LE---_1RF0LE_1LG0RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LC0RD_1RE---_1LF0RE_1RG0LA_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
