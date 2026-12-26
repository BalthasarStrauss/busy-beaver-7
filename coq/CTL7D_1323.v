(* CTL7D_1323.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1323) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_00 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_---0RF_---1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_---0LF_---1LG_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD0LG_1RE1RB_1LF---_0RD0LA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_0RD0RG_1LE1LB_1RF---_0LD0RA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_02 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LF_0LA1LE_0LG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RF_0RA1RE_0RG0LB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_03 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RB_1LE1LF_0RD0LA_0RE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LB_1RE1RF_0LD0RA_0LE0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA1RF_1RB0RF_0LG0LD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA1LF_1LB0LF_0RG0RD_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_05 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LA_1RB0LA_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RA_1LB0RA_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_06 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LA0LA_1RB1LF_1LB---_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RA0RA_1LB1RF_1RB---_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_07 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LA0LA_1RB1RF_1LG1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RA0RA_1LB1LF_1RG1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_0RD0LA_0RE1RC_1LF1LA_1LA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_0LD0RA_0LE1LC_1RF1RA_1RA0RC_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0RB_1LE1LF_1LA1RA_1LC---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0LB_1RE1RF_1RA1LA_1RC---_1RB1LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_10 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD1RD_0RE1LG_1LA1RD_0LA1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_0LD1LD_0LE1RG_1RA1LD_0RA1RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1323_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1RE1LF_0LD1RG_1LA1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1LE1RF_0RD1LG_1RA1RD_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LC1RD_1RE0LG_1LF1RA_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0RC1LD_1LE0RG_1RF1LA_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_0RG1RB_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_0LG1LB_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_0LF1RG_---0RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_0RF1LG_---0LA_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_15 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0LA_1LD1LE_1LA1RA_1RG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0RA_1RD1RE_1RA1LA_1LG0LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_16 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD1RB_0RE1LF_1LF1LC_0LA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD1LB_0LE1RF_1RF1RC_0RA1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_17 : ~halts (TM_from_str "1RB0LD_1LC0LB_1RE0RD_1LG1LE_1LA0RF_0RC0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_1LE0LD_1RG1RE_1RA0LF_0LC0LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_18 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD1LB_1LG0RE_---0RF_0LA0RC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD1RB_1RG0LE_---0LF_0RA0LC_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_19 : ~halts (TM_from_str "1RB0LD_1LC0LG_---1RA_0RF1LE_1LD0LA_1LB1RF_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_---1LA_0LF1RE_1RD0RA_1RB1LF_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_20 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1LA_1RE1LD_1RF1LA_1LA0RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_---1RA_1LE1RD_1LF1RA_1RA0LG_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1RC_1LF1LE_1RC1LA_1LA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1LC_1RF1RE_1LC1RA_1RA0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RA_1LG0LE_0RB1LA_1LA---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1LA_1RG0RE_0LB1RA_1RA---_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE1LD_0LC0LA_0RF1RB_1RG1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE1RD_0RC0RA_0LF1LB_1LG1LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1323_24 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RE1LA_0LA1LB_1RG0RF_1RB0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LC_1LE1RA_0RA1RB_1LG0LF_1LB0LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
