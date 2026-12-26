(* CTL7D_1836.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1836) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1RA1RF_0LG---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1LA1LF_0RG---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_01 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LE0LD_1LC0RE_1RF0LG_0LB0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RE0RD_1RC0LE_1LF0RG_0RB0LD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1836_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE1LD_0LC0RD_1LA---_0RA1LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RE1RD_0RC0LD_1RA---_0LA1RG_1LF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_03 : ~halts (TM_from_str "1RB1RA_1RC---_1LD0RC_1RA0LE_1LF0LD_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD0LC_1LA0RE_1RF0RD_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_04 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RF_1LE0RG_1LB0LB_1RC---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LF_1RE0LG_1RB0RB_1LC---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0RG_0RA1LE_1LD1LF_0LD0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0LG_0LA1RE_1RD1RF_0RD0RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_06 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RF_0LE1LE_1LB1LD_1LC1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD0LF_0RE1RE_1RB1RD_1RC1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_07 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_08 : ~halts (TM_from_str "1RB1RB_1LC0LB_0RD1LA_1RA0RE_0LF---_1RG0RC_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RB_0LD1RA_1LA0LE_0RF---_1LG0LC_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_09 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_1RE0LB_1RA1LF_1RF0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD1RC_1LE0RB_1LA1RF_1LF0LE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_10 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LG_1LE1LD_0RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RG_1RE1RD_0LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_11 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RG_0RF0LE_---0LC_1LG1LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD0LG_0LF0RE_---0RC_1RG1RF_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_12 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LA0LC_1LC1LC_0RG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1RE_1RA0RC_1RC1RC_0LG0LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_13 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD---_1RE1RD_1LF0RA_1RC0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD---_1LE1LD_1RF0LA_1LC0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_14 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD1RG_1LE0LC_0LF0LE_1RF1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD1LG_1RE0RC_0RF0RE_1LF1RD_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1836_15 : ~halts (TM_from_str "1RB1RC_0LC0RD_1LD0LB_1RE1LC_1RC1RF_1RG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_1RD0RB_1LE1RC_1LC1LF_1LG1LA_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_16 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1RE1LE_0LF1LD_1LG1LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1LE1RE_0RF1RD_1RG1RE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_17 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD1RB_1LE1LG_0LF0LD_1LG---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1RD1LB_1RE1RG_0RF0RD_1RG---_0RA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1836_18 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RD_0LE0LG_0RG0RF_0LC---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LD_0RE0RG_0LG0LF_0RC---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_19 : ~halts (TM_from_str "1RB1RC_0RC1LG_0LD1RB_1RE0LB_1LF0RF_1LA1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RG_0RD1LB_1LE0RB_1RF0LF_1RA1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_20 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1RA_0RA0LE_0LA0LE_0RB0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1LA_0LA0RE_0RA0RE_0LB0LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_21 : ~halts (TM_from_str "1RB1RC_1LA0LF_1LE1RD_0RE0RC_1LF0RG_0LD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_1RE1LD_0LE0LC_1RF0LG_0RD0RA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_22 : ~halts (TM_from_str "1RB1RC_1LA1LF_1RF1LD_---0LE_1RA0LC_1LG0RA_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_1LF1RD_---0RE_1LA0RC_1RG0LA_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_23 : ~halts (TM_from_str "1RB1RC_1LC---_0RG0LD_1LE0LA_0LF0RF_1RC1RB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LG0RD_1RE0RA_0RF0LF_1LC1LB_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1836_24 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0LE1LC_0LF1RG_1RA0LD_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0RE1RC_0RF1LG_1LA0RD_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
