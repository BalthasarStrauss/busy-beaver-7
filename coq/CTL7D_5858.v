(* CTL7D_5858.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5858) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_00 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_0LE1LG_1RF1RA_0RE1RF_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_0RE1RG_1LF1LA_0LE1LF_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_01 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LD_1LE0RC_1LF0RB_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RD_1RE0LC_1RF0LB_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_02 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_1RE1LF_1LB0RA_1LD0LG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_1LE1RF_1RB0LA_1RD0RG_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RF_0RC0RE_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LF_0LC0LE_1LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RF_0RC0RE_1RG---_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_05 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0RE1LF_0RA---_1LG0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0LE1RF_0LA---_1RG0RC_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_06 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA---_1LG0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LE0RD_0LE1RF_0LA---_1RG0RC_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_07 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LD0RF_1LF0LE_0LG0LC_0RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RD0LF_1RF0RE_0RG0RC_0LA0RD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_08 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LC0RD_0RE0RE_0RF0RC_1LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RC0LD_0LE0LE_0LF0LC_1RG---_0RG1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_09 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1LF_0RE0LD_1RA0RB_1LG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1RF_0LE0RD_1LA0LB_1RG1RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_10 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF0RD_1RA1LE_0LD---_1LG0LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RF0LD_1LA1RE_0RD---_1RG0RA_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LF1LD_0LE0LD_1RC1LB_---0RA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RF1RD_0RE0RD_1LC1RB_---0LA_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_12 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0RF_0RE1LD_0RB0LF_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0LF_0LE1RD_0LB0RF_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_13 : ~halts (TM_from_str "1RB1RC_0LC0RD_0RA1LB_1LE1RF_0LF---_0LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_0LA1RB_1RE1LF_0RF---_0RB0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_14 : ~halts (TM_from_str "1RB1RC_0RC0RA_0LD1LF_1LD0LE_1LA---_0RB1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LA_0RD1RF_1RD0RE_1RA---_0LB1RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_15 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RA0LD_1LC1LE_0RB0LF_1LA1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1LA0RD_1RC1RE_0LB0RF_1RA1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_16 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1RD_0RG1LE_0LD0LF_0LE0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1LD_0LG1RE_0RD0RF_0RE0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_17 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RF0LD_1RA0LE_1LD0LF_0LB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1LF0RD_1LA0RE_1RD0RF_0RB0LG_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_18 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RG0RD_1RG0LE_1LF---_0RC1LB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LG0LD_1LG0RE_1RF---_0LC1RB_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_19 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RD1LB_---0RE_0RA1RE_0LB1LG_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0LD1RB_---0LE_0LA1LE_0RB1RG_0LB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_20 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_0RE1LG_1RF---_1RG0RD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_0LE1RG_1LF---_1LG0LD_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_21 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RD0LC_1RA1LF_1RD1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0LD0RC_1LA1RF_1LD1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_22 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LA0RF_1RA0LE_0LC1LF_0RG1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RA0LF_1LA0RE_0RC1RF_0LG1RE_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5858_23 : ~halts (TM_from_str "1RB1RD_1RC0LG_0RD---_0RE1RD_1LF1LG_0LB0LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_0LD---_0LE1LD_1RF1RG_0RB0RF_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5858_24 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LE_1RF0LC_1LF1LC_0LC1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RE_1LF0RC_1RF1RC_0RC1LA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
