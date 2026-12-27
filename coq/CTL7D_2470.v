(* CTL7D_2470.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2470) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_1RE0LD_1LC0LF_1RA0RC_1RG1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1LE0RD_1RC0RF_1LA0LC_1LG1RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD0LC_1LE0LA_1RF---_1LA1RE_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD0RC_1RE0RA_1LF---_1RA1LE_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2470_02 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RD_1RE0LD_1LA0RF_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD0LD_1LE0RD_1RA0LF_1LA0LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_03 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1RA_1RF0LE_0RF0LD_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD1LA_1LF0RE_0LF0RD_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_04 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1LF0LG_1LA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1RF0RG_1RA0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_0RD0LF_1LD0RE_---1RF_1RA1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0LD0RF_1RD0LE_---1LF_1LA1RG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_06 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RA1RD_1LB0RG_1LF0RG_0RD0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RE_1LA1LD_1RB0LG_1RF0LG_0LD0RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_07 : ~halts (TM_from_str "1RB0RC_0LC1LE_0LE1LD_1LA0LD_1RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_0RE1RD_1RA0RD_1LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_08 : ~halts (TM_from_str "1RB0RC_0LC1RG_0LE0LD_1RE0RF_1RF1RB_1LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_0RE0RD_1LE0LF_1LF1LB_1RC0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_09 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LE_1LC1RG_0RF0LC_1LE1LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD0RE_1RC1LG_0LF0RC_1RE1RD_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_10 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD0LA_1LE1RA_1LB1LE_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD0RA_1RE1LA_1RB1RE_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_11 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD0LE_0LE0LF_1LF0RC_1RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD0RE_0RE0RF_1RF0LC_1LG1RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2470_12 : ~halts (TM_from_str "1RB0RC_1LA---_1RE1RD_1RC0RE_1LF1RA_0LG0LF_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LE1LD_1LC0LE_1RF1LA_0RG0RF_1LG1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_13 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1LC_1RE1LF_1LC0LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1RC_1LE1RF_1RC0RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_14 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD0LB_0RF1RE_0LA0RG_1LB---_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD0RB_0LF1LE_0RA0LG_1RB---_0RG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2470_15 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RD0LC_1RE1RA_0RF0RB_1LB1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LD0RC_1LE1LA_0LF0LB_1RB1LG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2470_16 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_1RD1LC_1LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_1LD1RC_1RG0LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_17 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LD1LB_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1RD1RB_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_18 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RE0LD_1LB1LA_1RA1RA_1LE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LE0RD_1RB1RA_1LA1LA_1RE1LG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_19 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD1LB_1LE0LD_1RF0LC_1LB0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD1RB_1RE0RD_1LF0RC_1RB0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_20 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RA1LD_1RA0LE_0LF0LB_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LA1RD_1LA0RE_0RF0RB_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_21 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LE0LD_1LB1RE_0RA0LG_1LD0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RE0RD_1RB1LE_0LA0RG_1RD0LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_22 : ~halts (TM_from_str "1RB0RC_1LC1LF_1LD0LB_0RE0LB_1RC1RA_1LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1RD0RB_0LE0RB_1LC1LA_1RG0RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_23 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_1RE0LG_1LC1LF_---0LC_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_1LE0RG_1RC1RF_---0RC_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2470_24 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LA1RD_0RC1LG_0LF1LE_1RD0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1RA1LD_0LC1RG_0RF1RE_1LD0RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
