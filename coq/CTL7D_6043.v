(* CTL7D_6043.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6043) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_00 : ~halts (TM_from_str "1RB0LC_1LA1RA_0LD1LF_1RE0LE_0RE1LA_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_0RD1RF_1LE0RE_0LE1RA_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0RF_1LE1LC_1RD0LC_---0RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0LF_1RE1RC_1LD0RC_---0LB_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_02 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LF1LD_1LE1LG_0RA---_1RG0RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0RF1RD_1RE1RG_0LA---_1LG0LG_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6043_03 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RD1LD_0LE0RG_1LF0LF_1LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0LD1RD_0RE0LG_1RF0RF_1RC0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_04 : ~halts (TM_from_str "1RB0LC_1LC0LA_1LE1RD_1LF0RC_1RC0LF_0LG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_1RE1LD_1RF0LC_1LC0RF_0RG1RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_05 : ~halts (TM_from_str "1RB0LC_1LC0RB_1RF1LD_0LE---_1LF1RB_1LA0RG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_1LF1RD_0RE---_1RF1LB_1RA0LG_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_06 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LF0LD_0RE---_0RB1RE_0RF1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_0RF0RD_0LE---_0LB1LE_0LF1RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_1RE0LA_0RF---_0RG0RB_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_1LE0RA_0LF---_0LG0LB_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LF0LD_1LA1RE_0RB1RG_0RG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RF0RD_1RA1LE_0LB1LG_0LG1RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LG1LD_0LE1LA_1RF0RF_0RE0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RG1RD_0RE1RA_1LF0LF_0LE0RG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LG1RD_1RA1LE_1LF0RB_---1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RG1LD_1LA1RE_1RF0LB_---1RG_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA0LD_1LB1LF_0RA1RB_---0LG_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA0RD_1RB1RF_0LA1LB_---0RG_1RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RB0LD_1RE1LA_1LB1RG_1RE1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LB0RD_1LE1RA_1RB1LG_1LE1LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD1LC_1LF0LE_---1LD_1LA0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD1RC_1RF0RE_---1RD_1RA0LG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_14 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA1RD_1LB0RD_1RF1LF_1LD0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA1LD_1RB0LD_1LF1RF_1RD0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_15 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RF_0RB1LE_1LG1LF_1RC0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LF_0LB1RE_1RG1RF_1LC0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_16 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RG_1LE0LD_1RC1LF_0LA1RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LG_1RE0RD_1LC1RF_0RA1LD_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_17 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1LA_1LE0LF_0LF0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD1RA_1RE0RF_0RF0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_18 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD1RG_1LE0LB_0RG1LA_---1RB_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD1LG_1RE0RB_0LG1RA_---1LB_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_19 : ~halts (TM_from_str "1RB0LD_0RC0RA_0LD1RG_0LE0LB_0RF1LE_0RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_0RD1LG_0RE0RB_0LF1RE_0LG1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_20 : ~halts (TM_from_str "1RB0LD_0RC0RC_0RD1RC_1LE1LG_1LA0RF_---0RE_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_0LD1LC_1RE1RG_1RA0LF_---0LE_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_21 : ~halts (TM_from_str "1RB0LD_0RC1LA_0RD0RB_1LD1LE_0RF0RC_---1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_0LD0LB_1RD1RE_0LF0LC_---1LG_1LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_22 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0LF_0LE1RC_0RE1LC_0LA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1LD0RF_0RE1LC_0LE1RC_0RA1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_23 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LD0LB_1LE1RA_1RF1LF_1LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RD0RB_1RE1LA_1LF1RF_1RG0LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6043_24 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_0LE1RD_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_0RE1LD_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
