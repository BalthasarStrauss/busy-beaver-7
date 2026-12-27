(* CTL7D_5665.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5665) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0RE_1LC1LF_0RD1RE_1RA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1LD0LE_1RC1RF_0LD1LE_1LA1RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_01 : ~halts (TM_from_str "1RB0RA_0LC---_1LE1RD_1RC1LA_1LG0LF_0RD0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC---_1RE1LD_1LC1RA_1RG0RF_0LD0RE_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_02 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1LD_0LB1LF_0RD0LC_1LA---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_1RE1RD_0RB1RF_0LD0RC_1RA---_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_03 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE1RA_0LF---_1RG1LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LF_1RE1RD_0RE1LA_0RF---_1LG1RC_1RA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5665_04 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RG_1RE---_1RA1LF_1LE0LB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LG_1LE---_1LA1RF_1RE0RB_1LD0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RB0LE_1LF---_1RB0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LB0RE_1RF---_1LB0RG_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RD0LD_1RA1LE_0LC0LF_1LG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0LD0RD_1LA1RE_0RC0RF_1RG---_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0LG_0RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_08 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LG0LD_1LE1RC_1LF---_0LC0LE_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RG0RD_1RE1LC_1RF---_0RC0RE_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RC_1LF---_0LC0LE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LC_1RF---_0RC0RE_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_10 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RG_1LF0LE_0RG0LD_1RC0RA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LG_1RF0RE_0LG0RD_1LC0LA_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_11 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1RB_1LE1LC_0RF0LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD1LB_1RE1RC_0LF0RF_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_12 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1RA_0LE1LE_1LA0LF_1LB1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD1LA_0RE1RE_1RA0RF_1RB1RD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_13 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD1RF_1LB0LE_0RF0LD_1RC1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RG_1RD1LF_1RB0RE_0LF0RD_1LC1RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_14 : ~halts (TM_from_str "1RB0RB_0LC0RE_0LA1LD_1LE0LC_1RA1LF_0RB0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_0RA1RD_1RE0RC_1LA1RF_0LB0RG_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_15 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RC1LE_0LD0LF_0LA1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0LC1RE_0RD0RF_0RA1RG_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_16 : ~halts (TM_from_str "1RB0RB_0RC0RC_1LD1LE_1LA0LC_0RF0LF_1LG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LC_1RD1RE_1RA0RC_0LF0RF_1RG1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_17 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD---_0LD1RA_1LF0RG_1LE0LE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD---_0RD1LA_1RF0LG_1RE0RE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_18 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LF1LG_---1LA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RB_1RB1LC_1RF1RG_---1RA_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_19 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RB0LB_0LG1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1LB0RB_0RG1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_20 : ~halts (TM_from_str "1RB0RB_0RC1LG_1RD0LE_1LE1RC_0LA1LF_1RB1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1LD0RE_1RE1LC_0RA1RF_1LB1RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_21 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RB_0LE0LG_0RA0LF_1LE1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LB_0RE0RG_0LA0RF_1RE1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_22 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LG1LD_0LE---_0RF1LE_0RG1RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RG1RD_0RE---_0LF1RE_0LG1LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD1RC_1LA1LE_0LG0LF_0RF0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD1LC_1RA1RE_0RG0RF_0LF0RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5665_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE1LD_1LC1LF_1RD0LG_0LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE1RD_1RC1RF_1LD0RG_0RD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
