(* CTL7D_453.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 453) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_00 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LA_1RE0RA_1LF1RG_1LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RA_1LE0LA_1RF1LG_1RC0RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_01 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RC_1RE0RF_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD0LC_1LE0LF_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_02 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE1RD_1RC0RA_0LF1LE_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE1LD_1LC0LA_0RF1RE_0LD0RG_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_453_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE---_1LF0RF_0RB0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE---_1RF0LF_0LB0RG_1RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_04 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RD1LA_0RE---_1LB0RA_0LG0LC_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1LD1RA_0LE---_1RB0LA_0RG0RC_0LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LE1RD_1LD1RB_1LA---_0LB0LG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1RE1LD_1RD1LB_1RA---_0RB0RG_0RB0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LA_1RE1RA_1LC---_1RE1LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LD1RA_1LE1LA_1RC---_1LE1RG_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_07 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_0RE1LD_1LF1LA_1LG0LC_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_0LE1RD_1RF1RA_1RG0RC_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_08 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LC1LA_0RC1RE_---1RC_1LA1LG_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RC1RA_0LC1LE_---1LC_1RA1RG_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_09 : ~halts (TM_from_str "1RB0LF_0LC0RF_---0RD_0LE0RG_1LA1LE_1RD1LA_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LF_---0LD_0RE0LG_1RA1RE_1LD1RA_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_10 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE1LF_1RF1RF_1LC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_1LE1RF_1LF1LF_1RC0RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_11 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE0RG_1LB0RA_1LB0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE0LG_1RB0LA_1RB0RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LD1LB_0RB0LG_0RF0RA_1LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RD1RB_0LB0RG_0LF0LA_1RC0LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_13 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1RD_1RE1RB_1LF0LB_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_---1LD_1LE1LB_1RF0RB_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_14 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LD1LD_1RE1LA_1RC1RA_1RC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1RD1RD_1LE1RA_1LC1LA_1LC0RE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_15 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RA_1RE1LD_1LA0RG_0LA1LF_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LA_1LE1RD_1RA0LG_0RA1RF_0LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_16 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RE_1LE0RF_0RC1LF_0LG0RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LE_1RE0LF_0LC1RF_0RG0LA_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_17 : ~halts (TM_from_str "1RB0LF_0RC0LA_0LD0LC_1RE1RA_0RF0RE_1LG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0RD0RC_1LE1LA_0LF0LE_1RG1RB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_18 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RA_1LE---_1RG0LA_0LG0LE_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LA_1RE---_1LG0RA_0RG0RE_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_19 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RE_1LB1LG_1LA0RB_1LD1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LE_1RB1RG_1RA0LB_1RD1LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_20 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RD_1RE1LF_1LD---_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LD_1LE1RF_1RD---_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RD_1LE0RB_0LA1LD_1RB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LD_1RE0LB_0RA1RD_1LB1RG_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_22 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE1LF_---1LB_0LG1LC_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_1RE1RF_---1RB_0RG1RC_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LE_1LE0LG_0RB1LC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RE_1RE0RG_0LB1RC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_453_24 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE1RG_1RD0LA_1RB0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE1LG_1LD0RA_1LB0RD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
