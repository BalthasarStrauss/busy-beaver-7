(* CTL7D_5966.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5966) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_00 : ~halts (TM_from_str "1RB0RD_0LC0LF_0LG1LD_1RA0LE_1LB0RF_0LD0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_0RG1RD_1LA0RE_1RB0LF_0RD0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_01 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0LE1LF_0RB1LE_0RG1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0RE1RF_0LB1RE_0LG1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_02 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_1RE1LF_---0RF_0LG1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_1LE1RF_---0LF_0RG1RC_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_03 : ~halts (TM_from_str "1RB0RD_0RC0RA_0LD---_1LE1RD_0RA1LF_0LC1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_0RD---_1RE1LD_0LA1RF_0RC1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_04 : ~halts (TM_from_str "1RB0RD_1LC0LC_0RA1LB_0RE1RD_1LB1RF_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_0LA1RB_0LE1LD_1RB1LF_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_05 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RF1LD_1LE0LF_1LB---_1RA0LG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LF1RD_1RE0RF_1RB---_1LA0RG_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LB1RA_0RE0RG_1LF---_0LF1RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RB1LA_0LE0LG_1RF---_0RF1LA_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RA_0RE0RF_0RF---_0RB1LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LA_0LE0LF_0LF---_0LB1RF_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_08 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA1RB_0LB0RC_0LF1LD_1LB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA1LB_0RB0LC_0RF1RD_1RB1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5966_09 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA---_1RE1RD_1RF1LA_1LG1LF_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA---_1LE1LD_1LF1RA_1RG1RF_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_10 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LD---_1RF0LE_0RE1LF_1RA0LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_0RD---_1LF0RE_0LE1RF_1LA0RG_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_11 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LC_1RB1LE_0LF0LA_1RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RC_1LB1RE_0RF0RA_1LG1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_12 : ~halts (TM_from_str "1RB0RE_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_13 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_0LE1RC_0RC1LC_0LA1LG_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RF_0RE1LC_0LC1RC_0RA1RG_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_14 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_0RA1LG_1RC1RF_0RG1RE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA1RD_0LA1RG_1LC1LF_0LG1LE_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_15 : ~halts (TM_from_str "1RB0RE_1LC0LF_---0LD_1LE0LF_1RA0RE_1LG1LB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_---0RD_1RE0RF_1LA0LE_1RG1RB_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_16 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_17 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RC_1LF0LE_1LA0RB_0LD1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0LC_1RF0RE_1RA0LB_0RD1RG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_18 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RD_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LD_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_19 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RB_0LD1RA_1LF0RG_0LE1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LB_0RD1LA_1RF0LG_0RE1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_20 : ~halts (TM_from_str "1RB0RF_1LB1RC_0LG1RD_1LE0LD_1RA0LD_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_0RG1LD_1RE0RD_1LA0RD_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_21 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RG1RD_1LE0LD_1RA0LD_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LG1LD_1RE0RD_1LA0RD_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_22 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LC_1RE0LE_1RA0LF_0LC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RC_1LE0RE_1LA0RF_0RC0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_23 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LA0LD_1LE---_0LC1LD_1RB1RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RA0RD_1RE---_0RC1RD_1LB1LG_0RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5966_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LB0LD_1LE1LG_1LF---_1LA0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RB0RD_1RE1RG_1RF---_1RA0LA_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
