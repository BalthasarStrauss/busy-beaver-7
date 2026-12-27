(* CTL7D_4283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_00 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RD0LB_1RE0RC_1LB0RF_1RG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_1LD0RB_1LE0LC_1RB0LF_1LG0RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_01 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LF1RA_0RB0LE_---0RC_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RF1LA_0LB0RE_---0LC_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_02 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LA0RF_1RG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RA0LF_1LG1LB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LF_1LE0RB_1RF0LB_---1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RF_1RE0LB_1LF0RB_---1RG_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LA0RB_0RF0LB_0LA---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LG_1RA0LB_0LF0RB_0RA---_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_05 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RG_1LG0LE_1LD1LA_1RD---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LG_1RG0RE_1RD1RA_1LD---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1RF_0RD1RF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1LF_0LD1LF_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_07 : ~halts (TM_from_str "1RB1LC_0LA0LC_1RD1LB_1RB0RE_1RF---_1RD1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RC_1LD1RB_1LB0LE_1LF---_1LD1LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LD_1LC1LE_1LF0RC_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RD_1RC1RE_1RF0LC_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LF_0RA0RE_1RF0LC_1RG1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RF_0LA0LE_1LF0RC_1LG1LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LE_---1RE_1LA0LA_0RG1RB_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1RE_---1LE_1RA0RA_0LG1LB_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_11 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RC0LD_1LB1RE_1RF1RG_0RD0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LC0RD_1RB1LE_1LF1LG_0LD0LC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_12 : ~halts (TM_from_str "1RB1LC_0LC---_1RE0LD_1RE0LG_0RF0RC_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1LE0RD_1LE0RG_0LF0LC_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_13 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0LA_1LE0RD_1LF0LC_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0RA_1RE0LD_1RF0RC_1LG0RE_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_14 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD0RA_0RE1LE_0LF---_1LA0LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD0LA_0LE1RE_0RF---_1RA0RG_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_15 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1RB_1LA1RF_1RG1LF_1RG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1LB_1RA1LF_1LG1RF_1LG0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_16 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LE_1LA0LD_0RF1RD_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD0RE_1RA0RD_0LF1LD_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_17 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0LE_1LB0LG_1RE0RF_0RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0RE_1RB0RG_1LE0LF_0LA0LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_18 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_0LE0LA_1RF0RE_1RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_0RE0RA_1LF0LE_1LB1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4283_19 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1LE0LB_1RF0LG_0RA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1RE0RB_1LF0RG_0LA0LB_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_20 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RF1RB_1LC1RD_---1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LF1LB_1RC1LD_---1LG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1LC_1LA0LD_0RB1RF_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD1RC_1RA0RD_0LB1LF_0LG0LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_22 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LE_1RA0RC_1LB0RE_---1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RE_1LA0LC_1RB0LE_---1LG_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_23 : ~halts (TM_from_str "1RB1LC_1LC0LG_1LF0LD_0LE---_0LC1LD_1RG0LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1RF0RD_0RE---_0RC1RD_1LG0RC_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4283_24 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LB_0LB1RE_0RF1RG_---1RC_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA0RB_0RB1LE_0LF1LG_---1LC_0LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
