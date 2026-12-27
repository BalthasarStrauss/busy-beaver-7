(* CTL7D_5998.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5998) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RB_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0LB_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_01 : ~halts (TM_from_str "1RB0RA_1LC1LF_0LG0LD_1RE1LA_1RF0RE_1LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_0RG0RD_1LE1RA_1LF0LE_1RB1LE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LA0LD_1LE1LF_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RA0RD_1RE1RF_1RA0LA_---0RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE0LF_1RA1LA_0RD1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE0RF_1LA1RA_0LD1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RF_1LB0LE_0RF0LD_1RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LF_1RB0RE_0LF0RD_1LC1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_05 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1LA0LE_0RF0LD_0RG1LA_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1RA0RE_0LF0RD_0LG1RA_0RB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_06 : ~halts (TM_from_str "1RB0RB_0RC0LC_0LD1RC_1LE1RD_---1LF_0LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RC_0RD1LC_1RE1LD_---1RF_0RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_07 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LF_1RG1LB_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RC_1RD1LC_1RE1RF_1LG1RB_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_08 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1LE_0LD1RB_1RF0RA_---1RC_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD1RE_0RD1LB_1LF0LA_---1LC_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_09 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_0LG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_0RF0RG_0RG---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_10 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1RE1RC_0LF1LG_---1LD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RB_1LE1LC_0RF1RG_---1RD_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RC0LB_1LG1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1LC0RB_1RG1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_12 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0LE1RC_0LA1LC_0LG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_0RE1LC_0RA1RC_0RG1RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0LD_1RC1LF_0RA0LC_0LG1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0RD_1LC1RF_0LA0RC_0RG1RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_14 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RG_1LE0LG_1LA1LF_0RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LG_1RE0RG_1RA1RF_0LA0RA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_15 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0LE_1RE1LC_1LD0RA_0RB1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0RE_1LE1RC_1RD0LA_0LB1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_16 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0LG_0RA1LE_---1LA_1LG1RB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0RG_0LA1RE_---1RA_1RG1LB_1RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_17 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE0LD_1LB---_1LF1LA_0RG1LE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE0RD_1RB---_1RF1RA_0LG1RE_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_18 : ~halts (TM_from_str "1RB0RC_0LC1RA_0RA1LD_0LE0LF_1LB0LG_1RB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_0LA1RD_0RE0RF_1RB0RG_1LB1RC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_19 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_0LD0RB_1RE1LD_1RC1RF_0RA0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5998_20 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD0RA_1LE0LA_0RB0LF_0LD1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_1RD0LA_1RE0RA_0LB0RF_0RD1RG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_21 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE0LD_0LC1LD_0RF0LF_---1RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE0RD_0RC1RD_0LF0RF_---1LG_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_22 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LA1LC_1RA1RE_---1RF_0RA0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1RA1RC_1LA1LE_---1LF_0LA0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_23 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LE1LD_0LC0LD_0RF0RB_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RE1RD_0RC0RD_0LF0LB_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5998_24 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RE0LD_0RE0LE_1LD0LF_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LE0RD_0LE0RE_1RD0RF_0LG0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
