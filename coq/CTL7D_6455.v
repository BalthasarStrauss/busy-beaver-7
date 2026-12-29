(* CTL7D_6455.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6455) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_00 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LC0RA_1RE0RB_1LE0LF_1LG---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RC0LA_1LE0LB_1RE0RF_1RG---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RC1LD_1LE0LG_0RF0LE_0LB1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LC1RD_1RE0RG_0LF0RE_0RB1LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA1LD_1LC0LD_1RF1RA_0LC1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LA1RD_1RC0RD_1LF1LA_0RC1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1RC0RF_0RA0LF_1LG1LB_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1LC0LF_0LA0RF_1RG1RB_1LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD---_1LE0RA_1RG0LF_1LG1LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD---_1RE0LA_1LG0RF_1RG1RC_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_05 : ~halts (TM_from_str "1RB0RF_0RC1LA_0RD1LF_1LE---_0LE1RA_1LF0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_0LD1RF_1RE---_0RE1LA_1RF0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LG_1RB1LB_0LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE1RG_1LB1RB_0RC1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6455_07 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD1RD_1LE---_0RB0LF_1LF1LA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD1LD_1RE---_0LB0RF_1RF1RA_1RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6455_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF1LD_1LE0LD_0RE0RF_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF1RD_1RE0RD_0LE0LF_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_09 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1LC_1RE1RF_0LA1RG_1RB0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1RC_1LE1LF_0RA1LG_1LB0RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_10 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD1LG_0LD1RA_0RC0RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD1RG_0RD1LA_0LC0LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_11 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA0LF_1RB0RF_0RD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA0RF_1LB0LF_0LD1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_0RE0LD_0LC0LB_0RF0RG_1RB0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0LE0RD_0RC0RB_0LF0LG_1LB0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_13 : ~halts (TM_from_str "1RB1LB_1RC0RG_0RD1LA_0LE1RF_0LD1RB_1LG---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_0LD1RA_0RE1LF_0RD1LB_1RG---_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_14 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LB0RD_1LA---_0RF0RF_1RD0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RB0LD_1RA---_0LF0LF_1LD0LG_1RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_15 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0LD_1LE1LG_0RB1LF_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0RD_1RE1RG_0LB1RF_1LG0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_16 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_0LE0LC_0LF1LB_0RF1RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_0RE0RC_0RF1RB_0LF1LG_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_17 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LD_1LD1LE_1RC0LF_1LB---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RD_1RD1RE_1LC0RF_1RB---_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_18 : ~halts (TM_from_str "1RB1LC_1LC1LE_0LB0LD_1RD1RA_1RG1RF_---0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RE_0RB0RD_1LD1LA_1LG1LF_---0LE_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_19 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RC0LF_0RE0LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_1RE1LB_0LC0RF_0LE0RE_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_20 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE1RG_0RG0LF_0RE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RB_1RE1LG_0LG0RF_0LE0RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_21 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0RG_1LF0LE_---0LD_0RC0LA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD0LG_1RF0RE_---0RD_0LC0RA_1RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_22 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1RF0LE_1LA1LF_0LC1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1LF0RE_1RA1RF_0RC1RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_23 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RC_1LE1LF_0LD0LA_1RF0RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LC_1RE1RF_0RD0RA_1LF0LG_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6455_24 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LC1RA_1LB1LA_0RG0LF_1LE1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RC1LA_1RB1RA_0LG0RF_1RE1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
