(* CTL7D_6113.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6113) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_00 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_1LE1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG0RF_1RE1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_01 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0RA_1RC1RE_1LF0RB_1RD0LF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_02 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_1LF1RE_1RD0RE_1LG1LD_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD---_1RF1LE_1LD0LE_1RG1RD_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_03 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0RF_0LG0LE_0LD1RF_0RC---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0LF_0RG0RE_0RD1LF_0LC---_0RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_04 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD0RB_1LE1RF_1LG1LF_1RC---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD0LB_1RE1LF_1RG1RF_1LC---_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_05 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD0RG_0LB0LE_1LB1LF_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1LD0LG_0RB0RE_1RB1RF_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_06 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LF1LD_0RB0RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RF1RD_0LB0LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_07 : ~halts (TM_from_str "1RB0RF_0RC1RA_0RD0LA_0LE0RA_1LF0LE_0LG---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_0LD0RA_0RE0LA_1RF0RE_0RG---_1RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_08 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RG_0LE1RA_0RB1LE_1LF1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LG_0RE1LA_0LB1RE_1RF1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6113_09 : ~halts (TM_from_str "1RB0RF_0RC1RA_1RD1RF_0RE---_1LE1LA_1LG0LF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1LD1LF_0LE---_1RE1RA_1RG0RF_0LB0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_10 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LC_1LE0RB_1LF1LC_1LG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RC_1RE0LB_1RF1RC_1RG0LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_11 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_0LC1LC_0LF0RF_1RG0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_0RC1RC_0RF0LF_1LG0RB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_12 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RF1LA_---0LE_0RB0LG_1LE1RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LF1RA_---0RE_0LB0RG_1RE1LC_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD1LC_1LE0LG_1LA0RA_0RC1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD1RC_1RE0RG_1RA0LA_0LC1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_1LE0RA_0LB0LF_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_1RE0LA_0RB0RF_0RC1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0RC1LD_1LF1RC_---0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0LC1RD_1RF1LC_---0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_16 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LB_1LA1LE_1LF0RA_0LC1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RB_1RA1RE_1RF0LA_0RC1RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_17 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE1LD_1LB0LD_0RF---_1LE0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE1RD_1RB0RD_0LF---_1RE0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_18 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_0RE1LE_0RA1LC_1RA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_0LE1RE_0LA1RC_1LA1RG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LC0RC_1LF1LG_0RB0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RC0LC_1RF1RG_0LB0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_1RA1LE_1LC0LE_1RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LA0RD_1LA1RE_1RC0RE_1LG---_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RG0LD_1LE1LG_1LF---_1LA0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LG0RD_1RE1RG_1RF---_1RA0LA_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LE1LG_1LF---_1LA0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RE1RG_1RF---_1RA0LA_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA1LE_1LF0LC_1LA0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA1RE_1RF0RC_1RA0LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6113_24 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LA1RD_---1RE_0RC1RF_0LA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RA1LD_---1LE_0LC1LF_0RA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
