(* CTL7D_601.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 601) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_00 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD0LG_1RE0LF_1RC0RD_---0LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD0RG_1LE0RF_1LC0LD_---0RG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_01 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD0LA_1RE1LF_1LD0RB_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD0RA_1LE1RF_1RD0LB_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_02 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA0RE_1RF1LE_1LD0RD_1LB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_1RA0LE_1LF1RE_1RD0LD_1RB0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_0LD0RA_1LE0LG_1RG1LF_0LA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0RD0LA_1RE0RG_1LG1RF_0RA---_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_04 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_1LE1LF_0LA0LD_0LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1LA_1RE1RF_0RA0RD_0RG1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_05 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LE_1LG1RF_0RD---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RE_1RG1LF_0LD---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_601_06 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0LA_0RE1RF_1LA0LC_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0RA_0LE1LF_1RA0RC_1RG0LG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_07 : ~halts (TM_from_str "1RB0LB_0RC1RF_0LD0RA_1LE0LF_0LA1LC_1LG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_0RD0LA_1RE0RF_0RA1RC_1RG0LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_08 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD1LA_1LE0LE_1RF0LD_0RA0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_1LD1RA_1RE0RE_1LF0RD_0LA0LD_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_09 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1LC1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1RC1LD_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_10 : ~halts (TM_from_str "1RB0LB_1LC0LD_0LE1LA_0LG0LB_1RE1RF_0RA0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0RE1RA_0RG0RB_1LE1LF_0LA0LF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0RC_1LE0RA_1LF1LB_1LC0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0LC_1RE0LA_1RF1RB_1RC0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_601_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_0RA1LF_1RA0RG_0LC1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RA0RD_0LA1RF_1LA0LG_0RC1LC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RF0LD_0LE1LA_1LC0RA_1LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LF0RD_0RE1RA_1RC0LA_1RG0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0RD_1RG0LE_1LB---_0RE1RC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0LD_1LG0RE_1RB---_0LE1LC_1RA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_15 : ~halts (TM_from_str "1RB0LB_1LC1LC_1RB1LD_1RE0LF_0RC0RD_1LD0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RC_1LB1RD_1LE0RF_0LC0LD_1RD0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_16 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LA1LD_0LE---_0RF0RG_0RG0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RA1RD_0RE---_0LF0LG_0LG0LG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1RA1LB_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1LA1RB_1LG1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_18 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RB_0LB1RG_1RA1LF_1LE1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LB_0RB1LG_1LA1RF_1RE1RB_---1LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_19 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0LE_0LA1LD_---0RA_0LG0RF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0RE_0RA1RD_---0LA_0RG0LF_0LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_20 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD---_1LE0LB_1LF0LD_1RA0LD_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD---_1RE0RB_1RF0RD_1LA0RD_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_21 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD0LE_0RC0LA_0RA1LF_1LF1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD0RE_0LC0RA_0LA1RF_1RF1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_22 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RA0LE_0RG0LD_1RA1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LA0RE_0LG0RD_1LA1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_23 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_601_24 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RF_1RE0LE_1LF0LD_1RE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LF_1LE0RE_1RF0RD_1LE0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
