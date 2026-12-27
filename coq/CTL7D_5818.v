(* CTL7D_5818.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5818) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_00 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RD_1LE1RD_0LG1LF_1LA0LC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LD_1RE1LD_0RG1RF_1RA0RC_0LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_01 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RE_0LE0LA_0LA0RF_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LE_0RE0RA_0RA0LF_0LG0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_02 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LF0LB_1LG0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_---0RE_1RF0RB_1RG0RD_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_03 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA0RF_0RE1LG_1LG0RB_0LA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA0LF_0LE1RG_1RG0LB_0RA0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_04 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RF0RE_1LE0RF_1RA0RD_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LF0LE_1RE0LF_1LA0LD_0RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_0RD1LG_---0RE_1RF1RE_0LF1RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_0LD1RG_---0LE_1LF1LE_0RF1LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LB0LD_0RE1LE_1RF0LB_---1RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RB0RD_0LE1RE_1LF0RB_---1LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LD_1RF0LE_0RD1LE_0RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RD_1LF0RE_0LD1RE_0LG0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5818_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LC0LD_1LA1RG_1RF---_1LA0LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_0RC0RD_1RA1LG_1LF---_1RA0RA_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_09 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_1RA0LE_1LA1LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LB_1LA0RE_1RA1RF_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_10 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD0LD_0LE1LD_0RF1RA_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD0RD_0RE1RD_0LF1LA_0LG1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_11 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RD_1RE1LD_---0LF_0RB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LD_1LE1RD_---0RF_0LB1RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD---_0RE0RD_1LF1LG_0LF1RC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD---_0LE0LD_1RF1RG_0RF1LC_1RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LB_---1RE_0RD1RC_0LG1LF_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RB_---1LE_0LD1LC_0RG1RF_0LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_14 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RC_0RB1LE_0LF0LA_1LG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LC_0LB1RE_0RF0RA_1RG1LC_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5818_15 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0LC_1LB0RE_---1RB_1RG1LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LD0RC_1RB0LE_---1LB_1LG1RA_1LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_16 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RG1RA_1LE0LE_0RF0LD_1LC0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1LG1LA_1RE0RE_0LF0RD_1RC0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_17 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RA_0RC0RB_0LF1LG_1LD0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LA_0LC0LB_0RF1RG_1RD0RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_18 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_1LG0LE_0RE1LA_1RG0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA---_1RG0RE_0LE1RA_1LG0RD_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5818_19 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LC_0RD0LE_0RF---_1LC1RF_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RC_0LD0RE_0LF---_1RC1LF_1LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_20 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RA_0RC1RE_0LB0LE_---1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LA_0LC1LE_0RB0RE_---1RG_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_21 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LG_0RC1RB_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RG_0LC1LB_0LG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_22 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0RE0LD_1LF0LG_1LA---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_0LE0RD_1RF0RG_1RA---_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_23 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_0LF0LE_1RB0RA_---1LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_0RF0RE_1LB0LA_---1RG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5818_24 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RC0LD_1RE---_0RF0LG_1RG1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RA_0LC0RD_1LE---_0LF0RG_1LG1LF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
