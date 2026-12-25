(* CTL7D_043.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 43) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_1RF1LA_0LG0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_1LF1RA_0RG0LA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_01 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_1RF1LE_0LG0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_1LF1RE_0RG0LA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_02 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1LA_0LE0LA_1RF1LE_1LE1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1RA_0RE0RA_1LF1RE_1RE1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LD0LE_1RA1LA_0RF1LE_1LC0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0RD0RE_1LA1RA_0LF1RE_1RC0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_04 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LE_0LE1LD_1RF0LG_1RB0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RE_0RE1RD_1LF0RG_1LB0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_1LC1LG_1RB1RF_0LB---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_1RC1RG_1LB1LF_0RB---_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LA_---0LE_1RB0LF_0LB1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1RA_---0RE_1LB0RF_0RB1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1RE1LD_0LB0LF_1RB1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1LE1RD_0RB0RF_1LB1RA_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LG_---0LE_1LA1LF_0LA1LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RG_---0RE_1RA1RF_0RA1RF_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_0LE1RG_1LA1LE_1LE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1RA_0RE1LG_1RA1RE_1RE0LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_0LE1RG_1LA1LE_1LE0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1RA_0RE1LG_1RA1RE_1RE0LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_043_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1RD_0LE1RG_1LA1LE_0LG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1LD_0RE1LG_1RA1RE_0RG0LA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LA_1RA0LE_1RF1LE_---1RA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RA_1LA0RE_1LF1RE_---1LA_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LF_0RE1LA_1LE1RA_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RF_0LE1RA_1RE1LA_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD0LF_0RE1LF_1LC1RG_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD0RF_0LE1RF_1RC1LG_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_15 : ~halts (TM_from_str "1RB0LC_1RC1LC_1LD1RE_0LB0LA_0RF0RC_1LF0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RC_1RD1LE_0RB0RA_0LF0LC_1RF0LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_16 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LB0LF_1LA1RE_0RF0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_0RB0RF_1RA1LE_0LF0RE_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_17 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD1LE_1LE0RF_0LB1LA_0RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1LD1RE_1RE0LF_0RB1RA_0LG1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_18 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD1LE_1LE0RF_0LB1LA_0RG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1LD1RE_1RE0LF_0RB1RA_0LG1LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_19 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD1LE_1LE0RF_0LB1LA_1RG1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1LD1RE_1RE0LF_0RB1RA_1LG1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_20 : ~halts (TM_from_str "1RB0LC_1RC1LE_1RD0LG_0RE0RF_1LC0LB_1LF1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1LD0RG_0LE0LF_1RC0RB_1RF1LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_21 : ~halts (TM_from_str "1RB0LC_1RC1RC_0RD0LE_1LE1RG_1LF0RC_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LC_0LD0RE_1RE1LG_1RF0LC_1RA1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_22 : ~halts (TM_from_str "1RB0LC_1RC1RC_1RD0LC_1RE1RG_1LF0RA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LC_1LD0RC_1LE1LG_1RF0LA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_23 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_1LA0LD_0RD0RF_0RB---_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RG_1RA0RD_0LD0LF_0LB---_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_043_24 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1RD_0RE1RD_0RA1RC_0LG---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RA1LD_0LE1LD_0LA1LC_0RG---_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
