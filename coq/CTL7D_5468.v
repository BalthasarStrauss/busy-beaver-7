(* CTL7D_5468.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5468) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1LE_1RB1LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1RE_1LB1RG_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LB_0RB0LG_0LC1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RB_0LB0RG_0RC1RE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LE_1RA0LG_0LC0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RE_1LA0RG_0RC0LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_1RE0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LE1RE_1LA0RG_1LE0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_1LE0RD_1RA0RB_0LA---_1LG0LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1RE0LD_1LA0LB_0RA---_1RG0RC_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_05 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_1LE0LD_1LB1LF_0RG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LB_1RE0RD_1RB1RF_0LG0RA_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RD_0RB1RE_1LA0LD_0LA0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LD_0LB1LE_1RA0RD_0RA0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_0RA1RE_1LF1LE_1LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LG_0LA1LE_1RF1RE_1RB0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_08 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RF_1LE1LA_0LF---_0RB0LG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_0LD1LF_1RE1RA_0RF---_0LB0RG_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5468_09 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_0RC0RF_0LF1LF_1RA1LG_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE1LD_0LC0LF_0RF1RF_1LA1RG_0RE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RE_1LC1LA_1LF0RB_0LF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LE_1RC1RA_1RF0LB_0RF0LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_11 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RA_1LF0LC_0RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LA_1RF0RC_0LG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_12 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1RA1LE_1LF0LC_0RA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1LA1RE_1RF0RC_0LA---_0LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_---1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RD1LC_---1RF_1LD1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LD1RC_---1LF_1RD1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB0RG_1LA---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LB0RF_1LB0LG_1RA---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LC0LD_0RD1LE_1RB0LA_1RE1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RC0RD_0LD1RE_1LB0RA_1LE1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_17 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1LE0LA_0RB0LA_0RA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RC_1RE0RA_0LB0RA_0LA1LF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_18 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_1RE1LF_0RD---_0RB0LA_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RF0RD_1LE1RF_0LD---_0LB0RA_0LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_19 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_1RA0LE_0LF1LF_0RF0LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_---0RD_1LA0RE_0RF1RF_0LF0RA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_20 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0RB_1RE1LD_0LC1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0LB_1LE1RD_0RC1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_1RD1LF_0RE1RD_1LB1LF_1RA1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1LD1RF_0LE1LD_1RB1RF_1LA1RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_22 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_0RG0LE_---0LF_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_0LG0RE_---0RF_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_23 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_1LB1LE_---1LF_1RG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LB_1RB1RE_---1RF_1LG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5468_24 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD1RG_1LF0RE_1LC1RA_0RB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD1LG_1RF0LE_1RC1LA_0LB1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
