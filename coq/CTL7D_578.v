(* CTL7D_578.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 578) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RE_1LA0LE_1RF0RG_0RB1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LE_1RA0RE_1LF0LG_0LB1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD1LA_1RE0LC_0RC0RF_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD1RA_1LE0RC_0LC0LF_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD1RF_1LD1LE_1RG1LB_1RE0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD1LF_1RD1RE_1LG1RB_1LE0LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_578_03 : ~halts (TM_from_str "1RB0RC_1RC0LE_0RD0LG_1RE1LE_1LF0RA_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_0LD0RG_1LE1RE_1RF0LA_0RB0RF_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_04 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1RA_1RE---_0LF1RF_1LB0RG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1LD1LA_1LE---_0RF1LF_1RB0LG_1LF1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_05 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RB_1LE1RG_1LF1LB_1RA1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_0LD0LB_1RE1LG_1RF1RB_1LA1RE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_06 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD0LE_1LE1RB_0LC1LA_1LC1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD0RE_1RE1LB_0RC1RA_1RC1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_578_07 : ~halts (TM_from_str "1RB0RC_1RC0LF_1RD1LG_1LE0RE_1RG0LB_---0LC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1LD1RG_1RE0LE_1LG0RB_---0RC_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_578_08 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD0RB_0RE1RA_0RF---_1LG0LB_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1LD0LB_0LE1LA_0LF---_1RG0RB_1RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_578_09 : ~halts (TM_from_str "1RB0RC_1RC0RA_0LD0LF_0RD1RE_1LC---_1LA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0RD0RF_0LD1LE_1RC---_1RA0RG_1RF0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_10 : ~halts (TM_from_str "1RB0RC_1RC0RA_0LD0RB_1LE0LE_0LG1LF_0LA---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0RD0LB_1RE0RE_0RG1RF_0RA---_1RB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_11 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_12 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_13 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RD_1RC0RE_---1LF_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1LD_1LC0LE_---1RF_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_14 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0LD_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD0RD_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_15 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0RE_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD0LE_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_16 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD1LB_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD1RB_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_17 : ~halts (TM_from_str "1RB0RC_1RC0RC_1LD0LF_1RG1RE_1RD0LC_1LE1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LC_1RD0RF_1LG1LE_1LD0RC_1RE1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_18 : ~halts (TM_from_str "1RB0RC_1RC0RD_0RD0RA_1LE0LF_1LB1RB_0LD0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_0LD0LA_1RE0RF_1RB1LB_0RD0RG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_19 : ~halts (TM_from_str "1RB0RC_1RC0RD_1LD---_0LE1LE_1RF1LD_0RB1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1RD---_0RE1RE_1LF1RD_0LB1LG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_20 : ~halts (TM_from_str "1RB0RC_1RC0RD_1LD---_0LE1RE_1RA0LF_1LG1LE_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LD_1RD---_0RE1LE_1LA0RF_1RG1RE_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_21 : ~halts (TM_from_str "1RB0RC_1RC0RE_0LD0LB_0RF0LE_1LF1LC_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_0RD0RB_0LF0RE_1RF1RC_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_22 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD0RB_1LE0RD_1LF0LG_1RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD0LB_1RE0LD_1RF0RG_1LA0RD_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_23 : ~halts (TM_from_str "1RB0RC_1RC0RE_1RD0RA_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1LD0LA_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_578_24 : ~halts (TM_from_str "1RB0RC_1RC0RE_1RD1LA_1LE1RG_1RB0LF_1LE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1LD1RA_1RE1LG_1LB0RF_1RE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
