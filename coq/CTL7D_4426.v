(* CTL7D_4426.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4426) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_00 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD0RE_0LE1LD_0RA1LF_1RA0RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD0LE_0RE1RD_0LA1RF_1LA0LF_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_01 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0LE_0RE1RG_1LF1LA_0LG---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1LD0RE_0LE1LG_1RF1RA_0RG---_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1RE1LG_1RA1LF_1RC1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1LE1RG_1LA1RF_1LC1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_03 : ~halts (TM_from_str "1RB0RC_0LC1RA_1LG1RD_1RE0LC_1LF0RD_1RB1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1RG1LD_1LE0RC_1RF0LD_1LB1RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LG0LD_1LE1LC_1LA---_1RC0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RG0RD_1RE1RC_1RA---_1LC0LF_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_05 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1RA1LD_---0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1LA1RD_---0LA_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_06 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1RE1RF_0RA0RE_1LD0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1LE1LF_0LA0LE_1RD0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA0LE_0RG0LF_1RD1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA0RE_0LG0RF_1LD1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_08 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LA_0LE0LF_1RA0LD_0RB1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RA_0RE0RF_1LA0RD_0LB1LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_09 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_0RG0LE_0RF1LF_0LA1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_0LG0RE_0LF1RF_0RA1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_10 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_1RG0LE_1RB1LF_0LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_1LG0RE_1LB1RF_0RA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_11 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD0LC_1LB0LA_1RF---_0RF1RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RE_1LD0RC_1RB0RA_1LF---_0LF1LG_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD---_0LD1LE_1LB0LE_0RF0RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD---_0RD1RE_1RB0RE_0LF0LG_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_13 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RE_1RF0LG_---1RD_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LE_1LF0RG_---1LD_0LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0RE_1RE0RD_0LB0LE_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0LE_1LE0LD_0RB0RE_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_15 : ~halts (TM_from_str "1RB1LF_0LC0RE_---1LD_1LA1RG_1RD1RE_0LA0RC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---1RD_1RA1LG_1LD1LE_0RA0LC_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_16 : ~halts (TM_from_str "1RB1LF_0RC1RD_0RD0LF_0LE0RF_1LC0LG_1LA0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_0LD0RF_0RE0LF_1RC0RG_1RA0RA_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_17 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LC0LD_0LE0LA_1LF---_0RB1LC_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RC0RD_0RE0RA_1RF---_0LB1RC_1LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_18 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LB0RD_0LE1RC_1LF0RE_0LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RB0LD_0RE1LC_1RF0LE_0RA0RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_19 : ~halts (TM_from_str "1RB1RD_0LC---_0RD1RC_1LE1RA_0LA1LF_0RC0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LD1LC_1RE1LA_0RA1RF_0LC0RG_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4426_20 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RD0LB_0RG1RE_1LF0RA_1LC1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LD0RB_0LG1LE_1RF0LA_1RC1RF_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_21 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RC1LD_0LE1LG_1RA0LF_0RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_0LC1RD_0RE1RG_1LA0RF_0LA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4426_22 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LD_0LE0RD_1LB1LA_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_0LA0RD_0RE0LD_1RB1RA_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
