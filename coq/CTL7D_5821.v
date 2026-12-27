(* CTL7D_5821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD0RD_0RF1LE_1LB1LG_0RA---_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD0LD_0LF1RE_1RB1RG_0LA---_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_1LE1LB_0LF---_0LG0LD_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LA1RD_1RE1RB_0RF---_0RG0RD_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_02 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RE0LD_1LB0LG_1LF1RE_---0RA_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_0LE0RD_1RB0RG_1RF1LE_---0LA_0RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5821_03 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA1RG_---0RA_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA1LG_---0LA_0RG0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_04 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LD1LB_1LE0RA_1RD---_0RD0LG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RD1RB_1RE0LA_1LD---_0LD0RG_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_05 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LG_0RF---_1RA0LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LE0RD_0LE1RG_0LF---_1LA0RE_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_06 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1LE_1LC0RD_0RA0LF_1RE1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1RE_1RC0LD_0LA0RF_1LE1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_07 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_0RA0LE_1LF0LE_0LA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LA_0LA0RE_1RF0RE_0RA0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD0LC_1LE1RF_---1LC_0RB1LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD0RC_1RE1LF_---1RC_0LB1RF_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_09 : ~halts (TM_from_str "1RB1RB_0RC1LF_1RD1LA_0RE1RE_1LC1RD_1LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RF_1LD1RA_0LE1LE_1RC1LD_1RG0RB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_10 : ~halts (TM_from_str "1RB1RB_1LC0LC_1RG1LD_0LE0RA_0RF1LB_1LE1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_1LG1RD_0RE0LA_0LF1RB_1RE1LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_11 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0LG0LE_0RE1LB_0LA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0RG0RE_0LE1RB_0RA1RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_12 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE1RG_0RB0LF_0LE0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE1LG_0LB0RF_0RE0RD_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_13 : ~halts (TM_from_str "1RB1RC_0LA1RF_0RD0RC_1LE1LG_0LE1RA_1LG---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_0LD0LC_1RE1RG_0RE1LA_1RG---_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_14 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RF1LD_1LE0LB_1LC0RA_1RG1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_0LF1RD_1RE0RB_1RC0LA_1LG1LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_15 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD1RA_---1LE_0RA0LF_1LG1LE_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD1LA_---1RE_0LA0RF_1RG1RE_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_16 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1RF1LG_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1LF1RG_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_17 : ~halts (TM_from_str "1RB1RC_1RC---_0LD0RG_1LE1RD_0RD1LF_1LG0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0RD0LG_1RE1LD_0LD1RF_1RG0RE_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_18 : ~halts (TM_from_str "1RB1RD_0LB1RC_1LB0RD_0RE0RC_1RF0LG_1LA---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1RB0LD_0LE0LC_1LF0RG_1RA---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_19 : ~halts (TM_from_str "1RB1RD_0LC0RD_---1LD_0RE1RD_1LB1LF_1LG0LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LD_---1RD_0LE1LD_1RB1RF_1RG0RG_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5821_20 : ~halts (TM_from_str "1RB1RD_0RC1RG_0RD---_0RE0RE_1LF0RD_0LF1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_0LD---_0LE0LE_1RF0LD_0RF1RA_0LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_21 : ~halts (TM_from_str "1RB1RD_1LB0RC_---0RD_1RE1RC_1LF0RF_1RG1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB0LC_---0LD_1LE1LC_1RF0LF_1LG1RG_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_22 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE0RD_1LF0RG_1LE0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE0LD_1RF0LG_1RE0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_23 : ~halts (TM_from_str "1RB1RD_1LC---_1RG0RA_1LE1RA_0RC0LF_0LE0LD_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG0LA_1RE1LA_0LC0RF_0RE0RD_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5821_24 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RA0LB_0RE---_1RB1RA_0LG1LE_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LA0RB_0LE---_1LB1LA_0RG1RE_0LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
