(* CTL7D_6317.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6317_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1LC_1LE0RB_0LA1LG_0RD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD1RC_1RE0LB_0RA1RG_0LD0RB_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6317_01 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD1LB_0RE0LF_1RC1RE_0LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD1RB_0LE0RF_1LC1LE_0RA0RD_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RB_0LE1RA_0LE1LA_0RD---_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LB_0RE1LA_0RE1RA_0LD---_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_03 : ~halts (TM_from_str "1RB0LG_1RC0LF_0RD0RC_1RE0RB_0RF---_1LF1LA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0LD0LC_1LE0LB_0LF---_1RF1RA_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_0RE0RB_1RF1LC_1LA1RC_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_0LE0LB_1LF1RC_1RA1LC_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_05 : ~halts (TM_from_str "1RB0LG_1RC1LE_0LD1LF_0RD1RE_1LC1RF_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0RD1RF_0LD1LE_1RC1LF_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_06 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD1RD_1LB1RD_1LF0LB_0LG---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RE_0LD1LD_1RB1LD_1RF0RB_0RG---_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LE_1LF0RG_0LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RE_1RF0LG_0RC0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_08 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_0LE0LF_1LA1RG_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RB_0RE0RF_1RA1LG_0LG---_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_09 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1LC_0LG0LE_0LE1LF_1RA1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD1RC_0RG0RE_0RE1RF_1LA1LA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_10 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0RG_1LE0LD_1LF---_0RA0LG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0LG_1RE0RD_1RF---_0LA0RG_0RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1LB_---0LE_1LF1RB_0RG0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1RB_---0RE_1RF1LB_0LG0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_14 : ~halts (TM_from_str "1RB0RD_0RC1LC_0RD1LA_1LE0RF_0LE1RA_1RG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RC_0LD1RA_1RE0LF_0RE1LA_1LG0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_15 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_1LE1LF_1RA1LB_0LG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_1RE1RF_1LA1RB_0RG---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_16 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RE0LD_0RF---_0RG0RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LE0RD_0LF---_0LG0LD_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_17 : ~halts (TM_from_str "1RB0RD_1RC---_1LC0RA_0RE0LB_1RF0LC_1LF0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RC0LA_0LE0RB_1LF0RC_1RF0RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6317_18 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LA0LC_1RA1RE_0RA1LF_0LG---_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RA0RC_1LA1LE_0LA1RF_0RG---_0RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_19 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RB_---1LA_0LD0LF_1RB1LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0LB_---1RA_0RD0RF_1LB1RG_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_20 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD---_0RF0RB_1LG0RD_0RE1LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD---_0LF0LB_1RG0LD_0LE1RC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_21 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_1RF0LE_1LF1LG_1RB1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RD1LC_1LF0RE_1RF1RG_1LB1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6317_22 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LB1LB_0RA1LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RB1RB_0LA1RF_1RA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_23 : ~halts (TM_from_str "1RB0RG_0RC0RF_0RD1LF_1LE---_0LE1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_0LD1RF_1RE---_0RE1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6317_24 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LC_0LE1LC_0RF---_0RG1RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0RC_0RE1RC_0LF---_0LG1LF_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
