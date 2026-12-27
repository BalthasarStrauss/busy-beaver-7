(* CTL7D_3081.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3081) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_00 : ~halts (TM_from_str "1RB0RE_1LC0LD_---1LD_1LE1LF_1RA1LE_1RC0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_---1RD_1RE1RF_1LA1RE_1LC0RG_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RB0LD_1RE0LC_1RB0RF_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LB0RD_1LE0RC_1LB0LF_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA1LD_0LC1LF_0LA0RC_1LG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA1RD_0RC1RF_0RA0LC_1RG---_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_---1RD_0LA1LE_1LD1RF_0RE1LB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_---1LD_0RA1RE_1RD1LF_0LE1RB_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_---1LD_1LE0LG_1LF1RA_1LG0LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_---1RD_1RE0RG_1RF1LA_1RG0RC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LG_---1LF_1RD1LA_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RG_---1RF_1LD1RA_0LF0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_1RA0RF_1LF1LB_1RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_1LA0LF_1RF1RB_1LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_0RA0RB_1LE1LF_1RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_0LA0LB_1RE1RF_1LG0RB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LC0LG_1RF---_0LC0RC_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_1RC0RG_1LF---_0RC0LC_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1LD_1LB0LC_0LA0RF_---0RC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA1RD_1RB0RC_0RA0LF_---0LC_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RG_1RF---_1LG0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LG_1LF---_1RG0LD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RG_1RF---_1RG0RD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LG_1LF---_1LG0LD_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RG0LD_1LE0LF_1RA1LE_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LG0RD_1RE0RF_1LA1RE_0RG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_1RA1RD_1RF0RG_1RB1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_1LA1LD_1LF0LG_1LB1LF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RA_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF1LA_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RG_1RA---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF1LG_1LA---_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_16 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA1LD_0LB0LD_1RC0RF_1RC---_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LA1RD_0RB0RD_1LC0LF_1LC---_1RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3081_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RG0LD_1LA1LD_0RF1RC_1LA0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LG0RD_1RA1RD_0LF1LC_1RA0RA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_0RE0LE_1RG0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RC_0LE0RE_1LG0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LG0RF_---0RC_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RG0LF_---0LC_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RE0LC_1RA1LE_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1LE0RC_1LA1RE_1RA1LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_21 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LD_1RE1LC_1RA0LE_1RG1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RD_1LE1RC_1LA0RE_1LG1LC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1RD_1LD0LE_1RA0LC_1LE1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1LD_1RD0RE_1LA0RC_1RE1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE1LD_0LC0LA_1RF0RD_---0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE1RD_0RC0RA_1LF0LD_---0LG_1LA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3081_24 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD---_1RF1LE_1RF0LD_1RA0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD---_1LF1RE_1LF0RD_1LA0RG_0RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
