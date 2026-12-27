(* CTL7D_5473.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_00 : ~halts (TM_from_str "1RB1LB_0LC0LE_1RE0RD_0RC---_1RF0LG_1LG1RE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_1LE0LD_0LC---_1LF0RG_1RG1LE_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_01 : ~halts (TM_from_str "1RB1LB_0RC0RB_0RD0RF_1LE0LG_0LE1RA_0RD---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_0LD0LF_1RE0RG_0RE1LA_0LD---_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_02 : ~halts (TM_from_str "1RB1LB_1LC---_0LE0LD_0LB0LD_0RF0RB_0RG1RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RE0RD_0RB0RD_0LF0LB_0LG1LF_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_03 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RG1LD_0LE1LC_1RF---_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LG1RD_0RE1RC_1LF---_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_04 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_0RE0LC_0RF1RE_1LB0LA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LG_0LE0RC_0LF1LE_1RB0RA_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_05 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD0LE_1RA0RD_0LF---_0LG1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD0RE_1LA0LD_0RF---_0RG1RG_1RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5473_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LB0LF_1RF1RE_1LD0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RB0RF_1LF1LE_1RD0LC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_1LA1LE_0LA1RB_0RG---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_1RA1RE_0RA1LB_0LG---_1RE0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_1LE---_0RE0RF_0LB1RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_1RE---_0LE0LF_0RB1LF_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_09 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LF0RD_1LE1RD_1RG1LF_0LA1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_0RF0LD_1RE1LD_1LG1RF_0RA1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0RD_1LF0LC_0RD---_1LD0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA0LD_1RF0RC_0LD---_1RD0LG_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_11 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_---0RG_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1RB1LC_1RC1RE_0RF0RA_---0LG_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RG0LC_0RF1LC_0RD0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LG0RC_0LF1RC_0LD0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LG0LC_0RF0RB_---0RB_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1RG0RC_0LF0LB_---0LB_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0RD_---1LE_1LF0RB_0RG0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0LD_---1RE_1RF0LB_0LG0RE_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_15 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RE_0LF1LA_0RC0LA_---0LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RA1LE_0RF1RA_0LC0RA_---0RG_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_16 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RD_1LE1LA_1RD0RF_0RD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD1LD_1RE1RA_1LD0LF_0LD1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_0LC1LE_1LF0LA_0RE0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RG_0RC1RE_1RF0RA_0LE0LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_18 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_0LA1RD_0LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_1LE0RC_0RA1LD_0RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_19 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0RG1LE_0LF0LA_0RA---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_0LG1RE_0RF0RA_0LA---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_20 : ~halts (TM_from_str "1RB1LD_1RC1LG_1LD0RF_1LB0LE_---0LF_1LD0RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_1RD0LF_1RB0RE_---0RF_1RD0LA_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_21 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_0RG0LE_1LF1LE_0LD1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_0LG0RE_1RF1RE_0RD1LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_22 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1LG_0RD0LE_1RF0LC_0RA---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RD1RG_0LD0RE_1LF0RC_0LA---_0LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_23 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LE1RE_0RG0LF_1RG1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LD_0RE1LE_0LG0RF_1LG1RD_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5473_24 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0RG_1LE---_0LA1RF_1LB0LE_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0LG_1RE---_0RA1LF_1RB0RE_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
