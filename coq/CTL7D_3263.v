(* CTL7D_3263.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3263) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1RE1LC_1RB1LF_0LG1LA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1LE1RC_1LB1RF_0RG1RA_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_01 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1LC_1LE0LA_1LE1LA_1LC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1RC_1RE0RA_1RE1RA_1RC0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_02 : ~halts (TM_from_str "1RB0LF_0RC1LE_0RD0LG_1RE---_1RF1RG_1LA0LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_0LD0RG_1LE---_1LF1LG_1RA0RF_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_03 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0LE_1LD0LC_1RF0LF_1RG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0RE_1RD0RC_1LF0RF_1LG1RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RA1RD_1RE1RD_1LA1LG_1LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LA1LD_1LE1LD_1RA1RG_1RA0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_05 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_---1RE_1LF1RE_1LD0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_---1LE_1RF1LE_1RD0RG_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3263_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RD0LD_1LE1RB_1LA0LE_0LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LD0RD_1RE1LB_1RA0RE_0RC0RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0LG_1RA---_0LD0LA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0RG_1LA---_0RD0RA_1LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3263_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LB_---1RE_0RF1LA_0LG1LA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RB_---1LE_0LF1RA_0RG1RA_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA---_1LG0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LB_0LB1RA_1RA---_1RG0RD_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RF1RD_1RB1LE_0LA1LD_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LF1LD_1LB1RE_0RA1RD_1RG0LC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_12 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RF0LD_0RE---_1LF0LC_1LA0LE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0LF0RD_0LE---_1RF0RC_1RA0RE_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1RD_0RB1RE_1LF0RC_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LD1LD_0LB1LE_1RF0LC_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_15 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RE_1LB1RG_1LF1RC_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LE_1RB1LG_1RF1LC_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_16 : ~halts (TM_from_str "1RB0LF_1RC0LB_1LD0RD_0RA1LE_1RG0LC_1LA0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1RD0LD_0LA1RE_1LG0RC_1RA0RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_17 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RC_1LE0RE_0LF1RG_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD1LC_1RE0LE_0RF1LG_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_0LA1LD_---0LF_1RA0LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_0RA1RD_---0RF_1LA0RG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3263_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RE_1LD0RC_1RF0LD_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LE_1RD0LC_1LF0RD_1RA1LG_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_20 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_---0LE_1RB1LA_1LG0LD_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LB_---0RE_1LB1RA_1RG0RD_1RE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_21 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE1RC_1LF1RB_0LA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE1LC_1RF1LB_0RA1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_22 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LE_0LA0LC_0RB0RA_1LG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RE_0RA0RC_0LB0LA_1RG---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RF_1RA1LE_1LG0RA_1LC1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LF_1LA1RE_1RG0LA_1RC1LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3263_24 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_1LA1RC_0LC1LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_1RA1LC_0RC1RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
