(* CTL7D_5559.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5559) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_1RD---_1LE1LG_0LE1RA_1LD0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1LD---_1RE1RG_0RE1LA_1RD0LG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LB_1LC0RE_0LF0LG_1RG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD0RB_1RC0LE_0RF0RG_1LG---_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1RE1RB_1LF1RE_---1LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_0LD0RG_1LE1LB_1RF1LE_---1RC_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_03 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RB_1LE---_0RG1LA_0LG0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LB_1RE---_0LG1RA_0RG0RA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_04 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD0LA_1LB0RA_0RG1LF_1LE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD0RA_1RB0LA_0LG1RF_1RE0RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_05 : ~halts (TM_from_str "1RB0LB_1RC0RG_0LD1RB_1LE0LE_0RF1LD_0RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_0RD1LB_1RE0RE_0LF1RD_0LA1LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_06 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LC_1RE1LB_1LG1RF_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RC_1LE1RB_1RG1LF_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_07 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD0RG_1LE1RD_0LA1LF_0LB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD0LG_1RE1LD_0RA1RF_0RB0RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_08 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LD_0RE0LG_0LF0RA_1LD---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RD_0LE0RG_0RF0LA_1RD---_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_09 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LG_1LE0LF_0RB0LF_1LA1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RG_1RE0RF_0LB0RF_1RA1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LE_1RA0LG_0RB0LF_1LA---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RE_1LA0RG_0LB0RF_1RA---_0RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_11 : ~halts (TM_from_str "1RB0LC_0RC1RA_0RD0RB_0RE0RG_1LF---_0LF0RA_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0LD0LB_0LE0LG_1RF---_0RF0LA_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_12 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RG_0LE0LF_0RA0LC_1LA1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD0LG_0RE0RF_0LA0RC_1RA1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5559_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LA_1LE1RF_1LA0RB_1RE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0RA_1RE1LF_1RA0LB_1LE0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_1LB1LG_1RA0RB_0LG---_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RF_1RB1RG_1LA0LB_0RG---_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_15 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD1LF_1RE0RE_0RE1LA_---0LG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_0RD1RF_1LE0LE_0LE1RA_---0RG_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_16 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD0LF_1RE---_0RA1RB_0LG1RF_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_0LD0RF_1LE---_0LA1LB_0RG1LF_0LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_17 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LC_0LB1RF_0RD1RA_0RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RC_0RB1LF_0LD1LA_0LG---_1RA0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_18 : ~halts (TM_from_str "1RB0LC_1LB1LA_0RD1LC_1RE1RF_1RB0RF_1RG0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_0LD1RC_1LE1LF_1LB0LF_1LG0LB_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_19 : ~halts (TM_from_str "1RB0LC_1LC0LG_0RE0LD_1LC0LC_0LF0RD_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0LE0RD_1RC0RC_0RF0LD_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_20 : ~halts (TM_from_str "1RB0LC_1LC1LA_0RD1LC_1LF1RE_1RD0RB_1LG1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RA_0LD1RC_1RF1LE_1LD0LB_1RG1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LG0RD_1RA1RE_1LF1RF_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RG0LD_1LA1LE_1RF1LF_0RA0RE_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_22 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RE1LA_0RG1RA_1LC1RF_0RA1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LE1RA_0LG1LA_1RC1LF_0LA1LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_23 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1LE0LD_0LA0LE_0LG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LA_1RE0RD_0RA0RE_0RG---_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5559_24 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_---0LE_---0LF_1LG1LE_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_---0RE_---0RF_1RG1RE_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
