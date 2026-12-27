(* CTL7D_3015.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3015) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_00 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD0LB_1RE0LC_0LA1RF_0RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD0RB_1LE0RC_0RA1LF_0LE0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_01 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD1LA_1RE1LF_1LA1RA_---0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD1RA_1LE1RF_1RA1LA_---0RG_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_03 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD---_1LE0LE_1RF0LD_1RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD---_1RE0RE_1LF0RD_1LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LE_1RC1LE_1RA0LD_1RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0RE_1LC1RE_1LA0RD_1LB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_05 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RF_1LE0RF_0LC0LG_0LB0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LF_1RE0LF_0RC0RG_0RB0LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_06 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB---_0LG0LA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB---_0RG0RA_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_07 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RD_1RE1LA_---0RF_1RB1RG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LD_1LE1RA_---0LF_1LB1LG_0RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_08 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0LA_1LE0RC_1LB0RA_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD0RA_1RE0LC_1RB0LA_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_09 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD0RG_1LE1LA_1RF0LC_1RB0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD0LG_1RE1RA_1LF0RC_1LB0LE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3015_10 : ~halts (TM_from_str "1RB1LD_0RC1RA_1RD0RG_1RE0LD_1RF0RF_1LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1LD0LG_1LE0RD_1LF0LF_1RA0LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_11 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RA_0LE---_1LG1LF_0LE0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LA_0RE---_1RG1RF_0RE0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_1LE---_0LA1LF_0RA0LE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_1RE---_0RA1RF_0LA0RE_0LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1LE_1LA0LC_0RE1RF_1RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1RE_1RA0RC_0LE1LF_1LD0LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD0LE_1LA0RF_0LA1RB_---1RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD0RE_1RA0LF_0RA1LB_---1LG_0LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_15 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0LA_0RF1RE_---1LC_1RG0LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC0RA_0LF1LE_---1RC_1LG0RF_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_16 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RD_1RE0LG_---0RF_0RG1LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LD_1LE0RG_---0LF_0LG1RA_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_17 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RD_1RE0LA_1LA1LE_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LD_1LE0RA_1RA1RE_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_18 : ~halts (TM_from_str "1RB1LD_1LB1RC_1LD0LA_1RE1LC_---1RF_0RG1RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1RD0RA_1LE1RC_---1LF_0LG1LE_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_19 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_1RE1LA_1RB1LF_---0LG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_1LE1RA_1LB1RF_---0RG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_0LC0LA_1LF0RG_0LB---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_0RC0RA_1RF0LG_0RB---_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_21 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA0LD_1LE1LF_1LC---_0RG1LA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA0RD_1RE1RF_1RC---_0LG1RA_0RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3015_22 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LB_1RE0LG_---0RA_1LG1RF_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RB_1LE0RG_---0LA_1RG1LF_0RB0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_23 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1LC0LE_0LF1LA_1RG0LF_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1LA_1RC0RE_0RF1RA_1LG0RF_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3015_24 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RG1RA_---0LE_1RF0LF_0RB1LD_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LG1LA_---0RE_1LF0RF_0LB1RD_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
