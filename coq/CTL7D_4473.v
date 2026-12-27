(* CTL7D_4473.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_00 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LD_0LF1RG_1LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RD_0RF1LG_1RA---_0LG0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_01 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0LD_1LE0RB_1RF0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0RD_1RE0LB_1LF0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0LD1LE_1LF0LE_1LB1LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_0RD1RE_1RF0RE_1RB1RA_0LG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_03 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LF0LD_1RE---_0RE0RB_1LA---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RF0RD_1LE---_0LE0LB_1RA---_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_04 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LF0LD_1RE---_0RE0RB_1LA0LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RF0RD_1LE---_0LE0LB_1RA0RD_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RG0LD_1LA---_0RE1RF_1LF0LC_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LG0RD_1RA---_0LE1LF_1RF0RC_0RG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_06 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_0LE1RE_0RE1RF_1RG---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_0RE1LE_0LE1LF_1LG---_1RC0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_07 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE0RG_1LB0RF_0RF0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE0LG_1RB0LF_0LF0LD_1RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1LA1LD_0RF1RF_0LG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA0RD_1RA1RD_0LF1LF_0RG1LB_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_09 : ~halts (TM_from_str "1RB0LC_0RC0RB_0LD0RF_0RE1LF_1LC1RC_1LG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LB_0RD0LF_0LE1RF_1RC1LC_1RG0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD1LC_1RE0LB_0RF---_0RG1RA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD1RC_1LE0RB_0LF---_0LG1LA_1LC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_11 : ~halts (TM_from_str "1RB0LC_1LC0LB_1LG1RD_0RD0RE_1LF0LC_0LF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RB_1RG1LD_0LD0LE_1RF0RC_0RF1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LF0LD_0RE0LG_1RF0RC_1LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RF0RD_0LE0RG_1LF0LC_1RA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_13 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LB_0RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RB_0LG1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF0LD_1LE---_0LC0LE_1LA0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF0RD_1RE---_0RC0RE_1RA0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_15 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LA_1LD0LE_0LF1LE_1RA---_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RA_1RD0RE_0RF1RE_1LA---_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_16 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0LE_0LA---_1LE1LF_1LG1RB_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD0RE_0RA---_1RE1RF_1RG1LB_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0RE1LF_1RF---_1RC0LF_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0LE1RF_1LF---_1LC0RF_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_18 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RD_0RB1RA_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD1LD_0LB1LA_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0RD_1LA0LD_0LA0RB_1LG---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE0LD_1RA0RD_0RA0LB_1RG---_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE1LD_1LA0LD_0LA0RB_1LG---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE1RD_1RA0RD_0RA0LB_1RG---_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE1LD_1RE1RF_1LA0RB_---1LA_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE1RD_1LE1LF_1RA0LB_---1RA_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_22 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD1LA_0RE0LG_0RF---_1RG1RF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD1RA_0LE0RG_0LF---_1LG1LF_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4473_23 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1LA_0LE1LG_1LF1LD_0RC1RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1RA_0RE1RG_1RF1RD_0LC1LF_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4473_24 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0LE_0RE0RB_1LF1LC_0LC1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0RE_0LE0LB_1RF1RC_0RC1LA_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
