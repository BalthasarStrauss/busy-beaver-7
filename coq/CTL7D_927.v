(* CTL7D_927.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 927) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_00 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LA0RD_0LG0RE_1RF0LA_0LC1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RA0LD_0RG0LE_1LF0RA_0RC1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_01 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LA0RD_1RG0RE_0LF---_0LD1RB_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RA0LD_1LG0LE_0RF---_0RD1LB_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LC0LD_1LG1RE_1RF---_0RG1RD_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RC0RD_1RG1LE_1LF---_0LG1LD_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0LE_1LA1RG_---1LF_0LB0LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0RE_1RA1LG_---1RF_0RB0RC_1LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0LE_1LA1RG_---1LF_0LG0LC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0RE_1RA1LG_---1RF_0RG0RC_1LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_05 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LD_1RE0LD_1RF0RD_1LB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RD_1LE0RD_1LF0LD_1RB0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_0LB0RB_0LG1LF_0LB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RE_0RB0LB_0RG1RF_0RB0RC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_07 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LE_0LB0RB_1LG1LF_0LB0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RE_0RB0LB_1RG1RF_0RB0RC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_08 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LF_1LE0RB_0LC0LB_---1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1RF_1RE0LB_0RC0RB_---1RG_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_09 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_0LB0RB_0LF1RG_1LD0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LE_0RB0LB_0RF1LG_1RD0LF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LA0LF_0RB0RF_0LG0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LE_1RA0RF_0LB0LF_0RG0LG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_11 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LE1RF_1LA0RD_0LC0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LE_1RE1LF_1RA0LD_0RC0LG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_12 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LE1RF_1LA0RD_0LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LE_1RE1LF_1RA0LD_0RC1LG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_13 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RF_0RE0LF_1LA---_0RG0RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LF_0LE0RF_1RA---_0LG0LA_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RF_1RE0LF_0LA0LG_0RE0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LF_1LE0RF_0RA0RG_0LE0LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_927_15 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LD1RE_0RE0LD_1RF---_1RG0RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RD1LE_0LE0RD_1LF---_1LG0LA_1RB1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_16 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0LG_1LE1RF_1RG0LA_0RE---_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0RG_1RE1LF_1LG0RA_0LE---_1LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_17 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RA_0RE0RG_0LF1LA_1RE1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LA_0LE0LG_0RF1RA_1LE1RF_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_18 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RA_1LE0RF_0LB1LE_1RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LA_1RE0LF_0RB1RE_1LG1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_19 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RB_0LE0RG_0LA0RF_1LD---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LB_0RE0LG_0RA0LF_1RD---_1LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_20 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RB_---0LE_0LF0LE_0RG0LA_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0LB_---0RE_0RF0RE_0LG0RA_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_21 : ~halts (TM_from_str "1RB1LB_1RC0LD_0LD1RE_---0LE_0LG1RF_1LD0RA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_0RD1LE_---0RE_0RG1LF_1RD0LA_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_22 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA---_1LE1LA_0LF0LE_1RF0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA---_1RE1RA_0RF0RE_1LF0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_23 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RA_1RE1RF_0LA1LC_0RG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LA_1LE1LF_0RA1RC_0LG---_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_927_24 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RF_0LE0LB_1RA1RC_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1LF_0RE0RB_1LA1LC_0RF0LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
