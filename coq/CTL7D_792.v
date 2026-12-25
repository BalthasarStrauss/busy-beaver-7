(* CTL7D_792.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 792) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_00 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD1RC_1LE0LA_1LF0LD_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD1LC_1RE0RA_1RF0RD_1LA1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_01 : ~halts (TM_from_str "1RB0RC_1LA---_0LE0RD_1LE0LC_1RF1LC_0RC1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RE0LD_1RE0RC_1LF1RC_0LC1LG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_02 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE1LD_1RC0LG_1LE0RD_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0LF1RD_0RE1RD_1LC0RG_1RE0LD_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_792_04 : ~halts (TM_from_str "1RB0RC_1LA1RF_---1RD_1LE0LE_1LA1LD_1RG0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_---1LD_1RE0RE_1RA1RD_1LG0LB_0RG1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_05 : ~halts (TM_from_str "1RB0RC_1LC---_0RF0LD_1LE1RD_0RF0LG_1RA1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LF0RD_1RE1LD_0LF0RG_1LA1LF_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_06 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_1LG1LB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_1RG1RB_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_07 : ~halts (TM_from_str "1RB0RC_1LC0LE_---1RD_1RF1LB_1RD0LD_1LG1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_---1LD_1LF1RB_1LD0RD_1RG1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_792_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1LA1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1RA1RC_1RG1LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_792_09 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RG1LD_1LE1RB_1RA0LF_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LG1RD_1RE1LB_1LA0RF_1RA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_0LE0RF_0RB---_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_0RE0LF_0LB---_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_---1RD_1RG0LE_1LD1LF_1LE1LG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_---1LD_1LG0RE_1RD1RF_1RE1RG_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_12 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RE0LD_1RA0LC_0RF1RB_1RG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LE0RD_1LA0RC_0LF1LB_1LG---_0RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_13 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LC0LD_1LE1LE_0RF0LF_1LA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RC0RD_1RE1RE_0LF0RF_1RA1RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF1LD_0LE1LG_1LC0LE_---0RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF1RD_0RE1RG_1RC0RE_---0LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_15 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_1LE0LE_1RF0LD_0RA0RD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_1RE0RE_1LF0RD_0LA0LD_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_16 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LC1RE_0RF1RA_1RG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD0RB_1RC1LE_0LF1LA_1LG0RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_17 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1LF_1RE1RA_0LC---_1RA1LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1LD1RF_1LE1LA_0RC---_1LA1RG_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_18 : ~halts (TM_from_str "1RB0RC_1RC0RD_1RD---_1LE1RA_0LG0LF_1LE0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1LD---_1RE1LA_0RG0RF_1RE0RE_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_19 : ~halts (TM_from_str "1RB0RC_1RC0RE_0LD1RF_0LE1LD_1RA0LE_0RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_0RD1LF_0RE1RD_1LA0RE_0LG1LC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_20 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0LF_0RC0LE_1RF0LD_1RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD0RF_0LC0RE_1LF0RD_1LC0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_21 : ~halts (TM_from_str "1RB0RC_1RC1LE_1RD0LC_0LB0RF_1RA1LB_0LE0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1LD0RC_0RB0LF_1LA1RB_0RE0LG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_22 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD1LC_1RE0LD_1RA0RA_0RG0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD1RC_1LE0RD_1LA0LA_0LG0RC_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_23 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD1LC_1RE0LB_1RA0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD1RC_1LE0RB_1LA0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_792_24 : ~halts (TM_from_str "1RB0RD_0RC---_1LC1RA_0RG1LE_0LF0LE_1RB1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RC1LA_0LG1RE_0RF0RE_1LB1RD_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
