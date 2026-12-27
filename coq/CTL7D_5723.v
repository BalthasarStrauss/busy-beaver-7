(* CTL7D_5723.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5723) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_00 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RB_1LC0RA_0RF0RC_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LB_1RC0LA_0LF0LC_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_01 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1RB_---0LE_1LA1LF_1LB0LG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1LB_---0RE_1RA1RF_1RB0RG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_02 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1RB_1LE1LC_0LG1LF_1RC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1LB_1RE1RC_0RG1RF_1LC0LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LC_1RA0LC_0RF---_0LA0RD_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RC_1LA0RC_0LF---_0RA0LD_0RE1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_04 : ~halts (TM_from_str "1RB0RE_1RC1LB_0RD1RA_1LA0RB_0LF0LE_0RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0LD1LA_1RA0LB_0RF0RE_0LG1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_05 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RE_0RA0LB_1RF0LA_---0RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB0LE_0LA0RB_1LF0RA_---0LG_0RG1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_06 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE1RD_0RA0LG_1LD1RA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1RE1LD_0LA0RG_1RD1LA_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_07 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0RB_0LE1LA_1LF1RA_1LG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LB_1RD0LB_0RE1RA_1RF1LA_1RG1LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_08 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RB_0LD1RA_1LF1RG_0LE0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LB_0RD1LA_1RF1LG_0RE0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_09 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RB_0LD1RC_1LE0RA_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LB_0RD1LC_1RE0LA_0LG0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_10 : ~halts (TM_from_str "1RB0RF_1LC---_1LG0LD_1LE1RF_1LF1LC_0RA1RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RG0RD_1RE1LF_1RF1RC_0LA1LG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5723_11 : ~halts (TM_from_str "1RB0RF_1LC0LC_0LD0LB_0RE1RF_0RA1RE_1RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_0RD0RB_0LE1LF_0LA1LE_1LE1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF1LD_0LE0LD_0LC0RC_0RA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF1RD_0RE0RD_0RC0LC_0LA1LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_13 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LD0LC_1LE1RA_1LA0RE_0LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RD0RC_1RE1LA_1RA0LE_0RA1RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LD_1LE0RG_1LF0LC_1LA0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD1RD_1RE0LG_1RF0RC_1RA0LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_15 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1LE0LE_0RA0RB_1RE---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1RE0RE_0LA0LB_1LE---_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_1RA1LE_1LC0LE_1RG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LA0RD_1LA1RE_1RC0RE_1LG---_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE1LG_1LF---_1LA0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE1RG_1RF---_1RA0LA_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RC0LD_1RA0LE_0RF1LF_1RD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LC0RD_1LA0RE_0LF1RF_1LD0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RF1LD_1LA1LE_1LG0LC_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_0LF1RD_1RA1RE_1RG0RC_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC0LB_0RA1RG_1LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC0RB_0LA1LG_1RA0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_21 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_0RA---_0RB1LA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_1RE1RG_0LA---_0LB1RA_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_22 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RF_1LC1LE_0LE1RA_0RB0RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LF_1RC1RE_0RE1LA_0LB0LG_0LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_23 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0LC_0LE0LC_1RA1RF_0RG---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0RC_0RE0RC_1LA1LF_0LG---_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5723_24 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RE_1LF1LC_1RC0RE_0LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LE_1RF1RC_1LC0LE_0RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
