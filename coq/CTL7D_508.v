(* CTL7D_508.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 508) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_00 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD0RE_1LE1RG_1RF0LA_---1RD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_0LD0LE_1RE1LG_1LF0RA_---1LD_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_01 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD---_1LF0RE_1LG1RD_1RE0LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD---_1RF0LE_1RG1LD_1LE0RC_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_02 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0LE_1RE0LD_0LF0RF_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0RE_1LE0RD_0RF0LF_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_03 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0LE_1RE0LD_0LF0RF_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0RE_1LE0RD_0RF0LF_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_04 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RE_0LA1LD_0RF0LA_0LA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0LE_0RA1RD_0LF0RA_0RA1RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_05 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RE_0LA1LD_0RF0LE_0LA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0LE_0RA1RD_0LF0RE_0RA1RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_508_06 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD0RF_0LB1LE_---0LA_0RG1LA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD0LF_0RB1RE_---0RA_0LG1RA_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_07 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1LF_1RA0LE_---0LF_0LG1LC_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1RF_1LA0RE_---0RF_0RG1RC_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_08 : ~halts (TM_from_str "1RB0LG_1RC0RG_1LD1RA_1LE0LD_0LF1LE_1LB---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LG_1RD1LA_1RE0RD_0RF1RE_1RB---_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_09 : ~halts (TM_from_str "1RB0LG_1RC1LA_0RD0RA_0RE1RF_0RF---_1LA1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_0LD0LA_0LE1LF_0LF---_1RA1RC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_10 : ~halts (TM_from_str "1RB0LG_1RC1LA_1RD0LD_0LE0LF_1LF1LC_0LB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1LD0RD_0RE0RF_1RF1RC_0RB0LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LB0RD_1LG0RE_0LF1RC_0RD---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RB0LD_1RG0LE_0RF1LC_0LD---_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD1LA_0RF0LE_---1RF_1LA1RD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD1RA_0LF0RE_---1LF_1RA1LD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RG_0RE0LF_1LF0RA_1LA---_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD0LG_0LE0RF_1RF0LA_1RA---_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RG_0RE0LF_1LF0RC_1LA---_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD0LG_0LE0RF_1RF0LC_1RA---_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_15 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RC_1LE0RE_1RD0LF_1LA---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LC_1RE0LE_1LD0RF_1RA---_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_16 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RC_1LE0RE_1RD0LF_1LA---_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LC_1RE0LE_1LD0RF_1RA---_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_508_17 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RF_1RE0LE_1LF1LA_0LD0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LF_1LE0RE_1RF1RA_0RD0LB_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_508_18 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RF_1RE0LE_1RF1LA_0LD0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LF_1LE0RE_1LF1RA_0RD0LB_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_19 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD1RF_1RE1RC_1LF0LE_1RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD1LF_1LE1LC_1RF0RE_1LB1RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_20 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_0LA0RE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_0RA0LE_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_21 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1LB0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1RB0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_22 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1LB0LA_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1RB0RA_0RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_23 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1RA0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1LA0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_508_24 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1RB0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1LB0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
