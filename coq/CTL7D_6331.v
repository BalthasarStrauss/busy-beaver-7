(* CTL7D_6331.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6331) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LD_1LE1LG_1LF0LC_0RB0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RD_1RE1RG_1RF0RC_0LB0LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_01 : ~halts (TM_from_str "1RB0RB_0RC0RE_1RD0RB_0LE---_1LG1LF_0LF1RA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1LD0LB_0RE---_1RG1RF_0RF1LA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_0RD0LE_1RE---_1LE0LF_0LF1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_0LD0RE_1LE---_1RE0RF_0RF1LG_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_03 : ~halts (TM_from_str "1RB0RB_1LB1RC_1LF0RD_1LE0RC_0LF1LB_1LG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_1RF0LD_1RE0LC_0RF1RB_1RG1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_04 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LE1LD_1LC0LG_1RE0LF_1LE0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RE1RD_1RC0RG_1LE0RF_1RE0LA_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_05 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_0RA0LE_0LE1RB_1LF1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LC_0LA0RE_0RE1LB_1RF1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_06 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_07 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1LD_1RE0LF_1RA1RD_1RC1LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LA1RD_1LE0RF_1LA1LD_1LC1RG_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_08 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0RC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_09 : ~halts (TM_from_str "1RB0RE_0LC---_0RC1RD_1LE1RF_0LA1LF_1LG0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0LC1LD_1RE1LF_0RA1RF_1RG0LD_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_10 : ~halts (TM_from_str "1RB0RE_1LB1LC_0LD0RA_0RA1LE_0LG0LF_1RD---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_0RD0LA_0LA1RE_0RG0RF_1LD---_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_1RA---_0RB0RE_1LG0RD_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF1RD_1LA---_0LB0LE_1RG0LD_0RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RB_---1LA_1RB1LF_0RG0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0LB_---1RA_1LB1RF_0LG0RG_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1LC_0RA0LD_---1RA_0RG1RB_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD1RC_0LA0RD_---1LA_0LG1LB_0RA1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_14 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LC_1LE1LB_1LF0LA_1RG0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0RC_1RE1RB_1RF0RA_1LG0LF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_15 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_0RB1RF_1LA0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_0LB1LF_1RA0RG_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_16 : ~halts (TM_from_str "1RB0RF_0RC1RD_0RD0RB_1LE---_0LE1RA_1LG0RG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_0LD0LB_1RE---_0RE1LA_1RG0LG_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_17 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LC0LD_0RE0LC_0LF1RA_1LA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RC0RD_0LE0RC_0RF1LA_1RA0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_1LE0LC_1LF0RB_1RA1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LG0RD_1RE0RC_1RF0LB_1LA1LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6331_19 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LC_0RA0LE_0LC1LD_1RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RC_0LA0RE_0RC1RD_1LA1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_20 : ~halts (TM_from_str "1RB0RF_1RC1LC_0RD1LA_1LE---_0LE1RA_0RC0RG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_0LD1RA_1RE---_0RE1LA_0LC0LG_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_21 : ~halts (TM_from_str "1RB0RG_0LC---_---1LD_1RE1LA_1LG0RF_0RG1RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_---1RD_1LE1RA_1RG0LF_0LG1LF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_22 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LB0LD_1RD1RA_1LF0RE_1LC---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RB0RD_1LD1LA_1RF0LE_1RC---_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC0RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6331_24 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LC_1LE0RD_0RG1LA_---0LE_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD0RC_1RE0LD_0LG1RA_---0RE_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
