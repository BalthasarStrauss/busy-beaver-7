(* CTL7D_1322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG1LA_0RG1RE_1LF---_1RA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG1RA_0LG1LE_1RF---_1LA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---1RF_0RG0LG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD1RC_1RA1LD_---1LF_0LG0RG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RA0LD_1LA0LF_0RA0RD_1LG---_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LA0RD_1RA0RF_0LA0LD_1RG---_0RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LG0LD_1LE0LE_1RB0LA_1RB1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RG0RD_1RE0RE_1LB0RA_1LB1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG1LD_1RE1LA_1RA0LE_1LC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG1RD_1LE1RA_1LA0RE_1RC1LF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RF0LD_0LE0RD_1LA0RA_1RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LF0RD_0RE0LD_1RA0LA_1LG---_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_06 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RE0RD_1LA0LB_0LF0RC_---1LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LE0LD_1RA0RB_0RF0LC_---1RG_0RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_07 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RD1LB_0RE0RA_1RA1RD_0LB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LD1RB_0LE0LA_1LA1LD_0RB1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_---0LD_1RE1LG_0RF1RA_1RA1LF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_---0RD_1LE1RG_0LF1LA_1LA1RF_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_09 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LG1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RG1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_10 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RF1LD_0LE1RA_0LB0LE_---0RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LF1RD_0RE1LA_0RB0RE_---0LB_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1322_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0RD_1LE1RB_0LF0LG_0LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0LD_1RE1LB_0RF0RG_0RC1RD_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_12 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LA0LD_0RE1LG_0LF---_0RF1LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RA0RD_0LE1RG_0RF---_0LF1RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0LE0RA_1RF1RG_1RD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_0RE0LA_1LF1LG_1LD0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_1LA0LD_1RA0RF_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_1RA0RD_1LA0LF_1RA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1LE_1LA1RD_1RF0RE_0RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD1RE_1RA1LD_1LF0LE_0LA1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_16 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD1LE_0RE1RG_1RF1RA_0LG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_0LD1RE_0LE1LG_1LF1LA_0RG1LD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_17 : ~halts (TM_from_str "1RB0LC_1RC1LE_1RD0LG_1LB1RF_1RF0LB_1RC0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1LD0RG_1RB1LF_1LF0RB_1LC0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_18 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LG_1LA1LE_---1LD_0RA1RA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0RG_1RA1RE_---1RD_0LA1LA_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_19 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_1LE0RF_1LA1LG_0RA---_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RD1RC_1RE0LF_1RA1RG_0LA---_1RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_20 : ~halts (TM_from_str "1RB0LD_0LC1RE_0RA1LD_1LA0LF_0RB1RC_1LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0LA1RD_1RA0RF_0LB1LC_1RA0RG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_21 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD0RC_1LA0RF_0RB0RF_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD0LC_1RA0LF_0LB0LF_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_22 : ~halts (TM_from_str "1RB0LD_0LC1RF_1LG1RD_1RE1LA_1LD---_0RF0RC_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_1RG1LD_1LE1RA_1RD---_0LF0LC_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_23 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_1LD0LE_0LF0RD_0RA0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LG_1RD0RE_0RF0LD_0LA0RF_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1322_24 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_1LE1LD_1RF1LE_0RA0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LG_1RE1RD_1LF1RE_0LA0RF_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
