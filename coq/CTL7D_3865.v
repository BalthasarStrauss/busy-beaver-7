(* CTL7D_3865.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3865) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RE_0RE---_1LF1RF_1LG0RB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LE_0LE---_1RF1LF_1RG0LB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_01 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RC_1LE1RB_1LF1RD_0LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LC_1RE1LB_1RF1LD_0RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_02 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1RA_1LE0LD_0LF1LE_1LG---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1LA_1RE0RD_0RF1RE_1RG---_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_03 : ~halts (TM_from_str "1RB0LG_1RC0RG_1RD1RF_1RE0RA_1LF1RB_---0LA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1LD1LF_1LE0LA_1RF1LB_---0RA_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_04 : ~halts (TM_from_str "1RB0LG_1RC1LG_1RD0RE_0LE0RA_1RF1LE_---1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RG_1LD0LE_0RE0LA_1LF1RE_---1LB_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_05 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LD1LE_---0LF_1LA0RD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RD1RE_---0RF_1RA0LD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_06 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LA_0LF1LE_1RB0RF_0RE0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RA_0RF1RE_1LB0LF_0LE0RC_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_07 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LC_1LE0LD_1RF1RG_---0RA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RC_1RE0RD_1LF1LG_---0LA_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RE_1LF0LC_1RB1LC_0LA1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LE_1RF0RC_1LB1RC_0RA1RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_09 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE0RG_0RF---_1LF1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE0LG_0LF---_1RF1RB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_10 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1RD1LE_1LE1LF_0RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1LD1RE_1RE1RF_0LG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC1LD_0LE0RC_1RF1LE_1RA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC1RD_0RE0LC_1LF1RE_1LA1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_12 : ~halts (TM_from_str "1RB0RA_0LC0RG_---1LD_1LE0LA_1RF0LD_0LA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_---1RD_1RE0RA_1LF0RD_0RA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3865_13 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LA0LD_0LE1LC_0RF0LF_1LB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LE_1RA0RD_0RE1RC_0LF0RF_1RB1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3865_14 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD1RA_1LE1RD_0RG0LF_1LB0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_1RD1LA_1RE1LD_0LG0RF_1RB0RE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_15 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RD_1LE0LC_1RF0LD_0LA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD0LD_1RE0RC_1LF0RD_0RA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_16 : ~halts (TM_from_str "1RB0RA_1LC0LA_1RE0LD_0LB0LF_1LB0RF_0RC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_1LE0RD_0RB0RF_1RB0LF_0LC0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_0RE0RC_1LF0LA_1RA---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD0RB_0LE0LC_1RF0RA_1LA---_0RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0LG_0LC1RE_1LB1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0RG_0RC1LE_1RB1RA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_19 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LA0LD_0RE1LE_1RF---_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1RA0RD_0LE1RE_1LF---_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3865_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE0LF_0RB0LE_---1LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE0RF_0LB0RE_---1RG_0RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3865_21 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD0LC_1RE0LC_0RA1RF_1RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RC_1RD0RC_1LE0RC_0LA1LF_1LG---_0RE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_22 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD0RA_1LE1RE_0LB0LG_1RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_0LD0LA_1RE1LE_0RB0RG_1LC0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_23 : ~halts (TM_from_str "1RB0RB_0LC0RE_---0RD_1LE1LA_0LF1LE_1RG0LG_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_---0LD_1RE1RA_0RF1RE_1LG0RG_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3865_24 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LE_1LE1RG_1LC0LF_1RB0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1LD0RE_1RE1LG_1RC0RF_1LB0RG_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
