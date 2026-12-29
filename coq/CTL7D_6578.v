(* CTL7D_6578.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6578) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_00 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0RF1LE_0RA1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0LF1RE_0LA1RD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_01 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_1RA1LB_1LA0RD_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_1LA1RB_1RA0LD_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_02 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_0RB1LE_0LD0LE_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_0LB1RE_0RD0RE_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_03 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_1LA1LE_1LA0LD_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_1RA1RE_1RA0RD_1RD0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6578_04 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0RA_1LE0LD_0RB1LC_1LE1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0LA_1RE0RD_0LB1RC_1RE1LG_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RA1RD_1LC0RE_1LF0RD_0LF0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LA1LD_1RC0LE_1RF0LD_0RF0RD_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6578_06 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RA_1LG0LE_1LC0RF_0RD---_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LA_1RG0RE_1RC0LF_0LD---_1LB1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_07 : ~halts (TM_from_str "1RB1RD_0LC1LB_0RD1LB_0RE1RA_---1RF_1RG0RG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_0LD1RB_0LE1LA_---1LF_1LG0LG_1RG1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6578_08 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA1LD_1RA0LE_0RA0LC_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1RA1RD_1LA0RE_0LA0RC_1LG---_1RE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_09 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0LD_1RF0LE_0LD1LD_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD0RD_1LF0RE_0RD1RD_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_10 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RA0LD_0LB1LG_1RA0RF_0RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LA0RD_0RB1RG_1LA0LF_0LA1LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG0LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG0RC_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_12 : ~halts (TM_from_str "1RB1RF_0RC0RF_1RD0LG_1LE0LE_1LA1LD_---1RC_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_1LD0RG_1RE0RE_1RA1RD_---1LC_0LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_13 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LA_1RE1LC_0RG0RF_1LB0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD1RA_1LE1RC_0LG0LF_1RB0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_14 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RA0RD_0LF1LE_0LB1RB_1RC0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LA0LD_0RF1RE_0RB1LB_1LC0RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_15 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD1RD_0LE0RC_1RF0LD_1RB1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD1LD_0RE0LC_1LF0RD_1LB1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_16 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LD0LC_0LE0LG_0RF1RA_1LE0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RD0RC_0RE0RG_0LF1LA_1RE0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_17 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB0LD_1LE0LG_0RA0RD_1RA---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LB0RD_1RE0RG_0LA0LD_1LA---_1RC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_18 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RB_1LE1LE_1LA1LD_0RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD1LB_1RE1RE_1RA1RD_0LG0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_19 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0LA_0LF0LE_0LC1LD_0RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0RA_0RF0RE_0RC1RD_0LB0RG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6578_20 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0RB_1LE0RF_1LA0LB_1RA---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0LB_1RE0LF_1RA0RB_1LA---_0LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
