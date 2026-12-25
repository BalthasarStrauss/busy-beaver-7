(* CTL7D_683.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 683) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_00 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD1LG_1LD1RE_1RA0RF_---1LB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD1RG_1RD1LE_1LA0LF_---1RB_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_01 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0LB_1RF0LA_1LC1RE_1RA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0RB_1LF0RA_1RC1LE_1LA1LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_02 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RA_1LF1LC_0RB0RB_1LA---_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LA_1RF1RC_0LB0LB_1RA---_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_03 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1LA_---0LA_1LF1RA_0LB1LC_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1RA_---0RA_1RF1LA_0RB1RC_1RE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RF_0LB0LE_1RF0LD_1RA0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1LF_0RB0RE_1LF0RD_1LA0LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_05 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD---_1LE1LD_1RA1LF_0LB1RF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD---_1RE1RD_1LA1RF_0RB1LF_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_06 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD0LE_1LC1RA_1RF0LC_0RB---_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD0RE_1RC1LA_1LF0RC_0LB---_0LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1RG_1RB1LE_1RF0LF_1LD1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1LG_1LB1RE_1LF0RF_1RD1RF_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LC_1RB1LC_1LF0RG_0LD---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RC_1LB1RC_1RF0LG_0RD---_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_09 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_1LF0LE_0RG0LD_1RB1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_1RF0RE_0LG0RD_1LB1RC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_1LF0LE_0RG0LD_1RC1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_1RF0RE_0LG0RD_1LC1RC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_1LF0LE_1RG0LD_1RB1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_1RF0RE_1LG0RD_1LB1RC_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RG_1RB1RE_1LC1LF_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LG_1LB1LE_1RC1RF_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_1LF0LA_1LD0RG_0LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LB_1RF0RA_1RD0LG_0RA0RD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RD_---1RE_1RF0LF_1LG1LF_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LD_---1LE_1LF0RF_1RG1RF_1LB1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_683_15 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RE_1LA0LD_1RF0LB_0LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LE_1RA0RD_1LF0RB_0RB1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_16 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RG_1RB1LE_1RF0LF_1LD1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LG_1LB1RE_1LF0RF_1RD1RF_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_683_17 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD---_1LE1LG_1RA0LF_1RC1LD_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD---_1RE1RG_1LA0RF_1LC1RD_0RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_18 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD0LF_1LA1RB_1LC1LE_---1LG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD0RF_1RA1LB_1RC1RE_---1RG_1LE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_19 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1RB_1LE0LD_1LB0LF_0LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD1LB_1RE0RD_1RB0RF_0RG1RD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_20 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD---_0LE1LA_1RF0LD_1RF0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD---_0RE1RA_1LF0RD_1LF0LG_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_21 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LF_1LA1LE_0LC1LC_0RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0RF_1RA1RE_0RC1RC_0LA1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_22 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0LF_1RF1LE_0LC1LC_0RA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0RF_1LF1RE_0RC1RC_0LA1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_23 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RG_1LE0LD_1RA0LF_1RE0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LG_1RE0RD_1LA0RF_1LE0LC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_683_24 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RA_0LF1LB_1LA---_0LG0LB_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD1LA_0RF1RB_1RA---_0RG0RB_0LG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
