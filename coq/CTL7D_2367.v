(* CTL7D_2367.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2367) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_00 : ~halts (TM_from_str "1RB1LG_1LC0LD_---1LD_1RE1RA_0RF1LB_0RB1LA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---1RD_1LE1LA_0LF1RB_0LB1RA_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_01 : ~halts (TM_from_str "1RB1LG_1LC0LE_---0RD_0RE1RD_1LF0LA_1LA1LF_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_---0LD_0LE1LD_1RF0RA_1RA1RF_1RE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_02 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LA1LD_1LB1LE_1RA0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RA1RD_1RB1RE_1LA0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RD0LC_0RE---_1LF1RE_0RC1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LD0RC_0LE---_1RF1LE_0LC1RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RA1RD_---1RE_1RF1RD_0RB1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0LA1LD_---1LE_1LF1LD_0LB1RF_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2367_05 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LG1LD_0RB---_1LA0RF_1LC0RB_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RG1RD_0LB---_1RA0LF_1RC0LB_1RE1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_06 : ~halts (TM_from_str "1RB1LG_1RC---_0LD0RE_0LA1LD_1RF1LB_1LG0RC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0RD0LE_0RA1RD_1LF1RB_1RG0LC_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_07 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RA_1RE1RB_1LF0LB_---1LE_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1LA_1LE1LB_1RF0RB_---1RE_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_08 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD1RF_0LE1LD_1RB0LA_---0RE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD1LF_0RE1RD_1LB0RA_---0LE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_09 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LB---_1LE0RA_1LF0LF_1LG0LE_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0RB---_1RE0LA_1RF0RF_1RG0RE_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_10 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LC_0RB1LE_1LA1LC_1RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RC_0LB1RE_1RA1RC_1LA1LF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_11 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_1LB0LE_---0LD_1LB1RF_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_1RB0RE_---0RD_1RB1LF_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_12 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LE_1LG0RE_---1LF_1LD0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RE_1RG0LE_---1RF_1RD0LA_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RE_1RF0RC_1LE1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LE_1LF0LC_1RE1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_14 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1RG_1RE0LE_1LB0LF_1LD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1LG_1LE0RE_1RB0RF_1RD1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_15 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RF_1LE1LD_1RA0LE_1RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LF_1RE1RD_1LA0RE_1LG0LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_16 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD0RG_1LE1LA_1RB1LF_0LB1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD0LG_1RE1RA_1LB1RF_0RB1RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_17 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1RE0RA_1LF1LG_0RC0LF_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1LE0LA_1RF1RG_0LC0RF_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_18 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LE_1LE0LF_0RA0RD_1LD0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0RE_1RE0RF_0LA0LD_1RD0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_19 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RE_1LE0LC_1LF0LD_0RA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LE_1RE0RC_1RF0RD_0LA1RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_20 : ~halts (TM_from_str "1RB1RA_0RC1LF_1RD1RA_1RE0RG_1LB1RG_1LB0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_1LD1LA_1LE0LG_1RB1LG_1RB0RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_21 : ~halts (TM_from_str "1RB1RA_0RC1LG_0RD0RF_1LE---_1LF0LG_0LA1LF_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_0LD0LF_1RE---_1RF0RG_0RA1RF_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2367_22 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_23 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD0RC_1RE---_1LF1LE_1RA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD0LC_1LE---_1RF1RE_1LA0RG_1RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2367_24 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RD0LB_0LA0RC_1LF0RB_---0LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LD0RB_0RA0LC_1RF0LB_---0RG_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
