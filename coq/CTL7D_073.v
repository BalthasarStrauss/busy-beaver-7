(* CTL7D_073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 73) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_00 : ~halts (TM_from_str "1RB0LF_1LC---_0RD1LC_1LA0RE_1RG1RD_0LE0LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0LD1RC_1RA0LE_1LG1LD_0RE0RA_1RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_073_01 : ~halts (TM_from_str "1RB0LF_1LC---_1LD1LC_1RE1LF_1RG0RA_1RE0LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RD1RC_1LE1RF_1LG0LA_1LE0RA_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_02 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_03 : ~halts (TM_from_str "1RB0LF_1LC0LD_1RA1RD_0LE1LB_0LC1RG_0LC1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_1LA1LD_0RE1RB_0RC1LG_0RC1LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_04 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LD0LB_1LE1LD_0RA0RG_1RE0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RD0RB_1RE1RD_0LA0LG_1LE0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_05 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LD0RD_1RE0LB_0RF1RA_0RG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RD0LD_1LE0RB_0LF1LA_0LG1LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_073_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LG1LD_1LE1LD_1LA0LB_0RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0RG1RD_1RE1RD_1RA0RB_0LG1RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD0LD_1LE1LD_1RA1LB_0RE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD0RD_1RE1RD_1LA1RB_0LE1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE0LD_1LE0LG_0RB1LC_1RA---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE0RD_1RE0RG_0LB1RC_1LA---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LF0LD_1LE0RA_1RD0LG_1RE0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RF0RD_1RE0LA_1LD0RG_1LE0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_073_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_0LC0LG_1LA0RA_1LA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_0RC0RG_1RA0LA_1RA0LF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_073_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_0LC1LG_1LA0RA_0RG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_0RC1RG_1RA0LA_0LG0LE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_073_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_0LC1LG_1LA0RA_1LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_0RC1RG_1RA0LA_1RA0LE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_073_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LE0LD_0RE1LG_1RA0RB_---1LB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0RE0RD_0LE1RG_1LA0LB_---1RB_1RA1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD1LA_1LE1LG_0LA---_1LD0LC_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LD1RA_1RE1RG_0RA---_1RD0RC_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_15 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_0LB1LG_1LF0RA_1RC0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_0RB1RG_1RF0LA_1LC0RD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_16 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_0LB1LG_1LF0RA_1RC1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_0RB1RG_1RF0LA_1LC1LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_17 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_0LB1LG_1LG0RA_1RC---_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_0RB1RG_1RG0LA_1LC---_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_18 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_1LB0LG_0RE1RF_1RD1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_1RB0RG_0LE1LF_1LD1RA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_19 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_1LG0RE_1LB1RE_1LB0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_1RG0LE_1RB1LE_1RB0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_20 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_1RE0RE_1LB1RE_0LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_1LE0LE_1RB1LE_0RG0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_21 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_1RE0RE_1LB1RE_1LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1RA_1LE0LE_1RB1LE_1RG0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1LF0RE_1LB1RG_0RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1RF0LE_1RB1LG_0LA1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA0LD_1RG1RC_1RA1LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA0RD_1LG1LC_1LA1RG_0RF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_073_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE1LD_0LC1LD_1RF1RE_1LG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE1RD_0RC1RD_1LF1LE_1RG0LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
