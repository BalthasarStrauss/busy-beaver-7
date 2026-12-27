(* CTL7D_5455.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5455) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5455_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RA1RD_0LF1LA_1RG1LD_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LA1LD_0RF1RA_1LG1RD_1LA1RF_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5455_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD1LC_1RA0LF_0RG1LD_0LD0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD1RC_1LA0RF_0LG1RD_0RD0RE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RD0LC_1LB0RA_1RA1LE_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LD0RC_1RB0LA_1LA1RE_---0RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_03 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD0LE_0RF0LC_0LD0RA_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD0RE_0LF0RC_0RD0LA_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_04 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_0RD0RA_1RC1RE_1LF0RB_1RD0LF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_05 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD1LE_0LD0RA_1LF1LG_1LE1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_1RD1RE_0RD0LA_1RF1RG_1RE1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_06 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LD1LC_0RE0LC_0RA1RE_---1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RD1RC_0LE0RC_0LA1LE_---1LG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RD0LB_1RA1LE_1RF0RE_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1LD0RB_1LA1RE_1LF0LE_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_08 : ~halts (TM_from_str "1RB0RF_1LC0RB_0RA0LD_1LE0LE_1LA1LG_1RA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0LA0RD_1RE0RE_1RA1RG_1LA0RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_0LC0LF_1RA---_1LG0RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_0RC0RF_1LA---_1RG0LA_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_10 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE1LD_1LB0LD_1RF---_1LA0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE1RD_1RB0RD_1LF---_1RA0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_11 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RA1LD_1LE1RF_1LB0LG_0RG0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LA1RD_1RE1LF_1RB0RG_0LG0LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_0RA1LB_0RA1RE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_0LA1RB_0LA1LE_---1LG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_13 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_0RE0RG_1LD0RA_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_0LE0LG_1RD0LA_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF0LD_0LE1LF_1LA---_0RA1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF0RD_0RE1RF_1RA---_0LA1RG_0RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_15 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_1LE0LD_0RA0RC_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_1RE0RD_0LA0LC_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_16 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0LC_0RA0LE_1LG1LC_1RA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0RC_0LA0RE_1RG1RC_1LA1LF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_17 : ~halts (TM_from_str "1RB0RG_0LC1LG_1LD1RC_1RE1LB_0RA1LF_---1LE_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RG_1RD1LC_1LE1RB_0LA1RF_---1RE_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_18 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LE_1LE1RC_0LA1LF_1LA1LG_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RE_1RE1LC_0RA1RF_1RA1RG_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_19 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RB_1LD1LE_0LE1RF_0RA---_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0LB_1RD1RE_0RE1LF_0LA---_0LB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_20 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RF_1LB0RB_1LF0RE_0RA0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LF_1RB0LB_1RF0LE_0LA0RD_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_21 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LD_1LE0LB_1LF1RE_1LC0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RD_1RE0RB_1RF1LE_1RC0RF_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_22 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RA_0LD1RA_1LE1RF_---1LC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0LA_0RD1LA_1RE1LF_---1RC_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_23 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LG_0LA0LF_1LG---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_0RE0RG_0RA0RF_1RG---_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5455_24 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1RC0LE_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1LC0RE_0RA1RF_1RG1RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
