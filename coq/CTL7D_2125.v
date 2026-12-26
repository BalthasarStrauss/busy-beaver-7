(* CTL7D_2125.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2125) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LC0LG_1RA---_1LG0RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE0RD_1RC0RG_1LA---_1RG0LE_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_0LE0RD_1RE1LD_1RG1LF_---1LA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0RE0LD_1LE1RD_1LG1RF_---1RA_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_1LE1RD_1LF0LE_1RA0LD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_1RE1LD_1RF0RE_1LA0RD_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_03 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RD_1RA1LE_0LF0LB_1RD1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LD_1LA1RE_0RF0RB_1LD1LB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RA_0LE0RB_1LF1LE_0LB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_0LD1LA_0RE0LB_1RF1RE_0RB1RF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1RE1RA_1LC0LF_0LE0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RE_1LE1LA_1RC0RF_0RE0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1LE0LD_1LF1RD_1RB0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1RE0RD_1RF1LD_1LB0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_07 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RE_0LB0LE_0RA0LF_0LD0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LE_0RB0RE_0LA0RF_0RD0LF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2125_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD0RD_1RA1LE_1LC0LE_1RC1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0RD0LD_1LA1RE_1RC0RE_1LC1RA_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_10 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_0RE0LD_1LF1RB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_0LE0RD_1RF1LB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2125_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RF_1RE1LB_0LA0LE_---0RA_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD0LF_1LE1RB_0RA0RE_---0LA_1RG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_12 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD1RF_1RA0LE_1LD0LD_0RE1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD1LF_1LA0RE_1RD0RD_0LE1LF_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_13 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD0RB_1LF0RE_1LC---_1LB0LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD0LB_1RF0LE_1RC---_1RB0RC_1LD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_14 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0LA_0LE0LD_0RF1LC_1RF0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0RA_0RE0RD_0LF1RC_1LF0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_15 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LD1LC_1RD0RE_0RG0RF_0RB1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_0RD1RC_1LD0LE_0LG0LF_0LB1LF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_16 : ~halts (TM_from_str "1RB1LA_0RC0LD_1RD0RF_1RE1LC_1LA1RG_0LA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1LD0LF_1LE1RC_1RA1LG_0RA0RF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_17 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_1LC0LF_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_1RC0RF_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_18 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD0LA_1RE1RF_1LF---_1LG1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD0RA_1LE1LF_1RF---_1RG1LC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_19 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RG_1LE0LF_1RB0LD_0LA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LG_1RE0RF_1LB0RD_0RA0RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_20 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RG_1LE0LE_0LF0LD_0RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LG_1RE0RE_0RF0RD_0LA0RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_21 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LC0LD_1RA0RF_0LF1RD_0LE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RC0RD_1LA0LF_0RF1LD_0RE0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_22 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA0RB_0RD1RE_1RC1LF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1RA0LB_0LD1LE_1LC1RF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_23 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LA_1LE1LB_1LA0LF_---1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0RA_1RE1RB_1RA0RF_---1RG_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2125_24 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LC1RD_---1RE_1RG0LF_0LA1LF_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RC1LD_---1LE_1LG0RF_0RA1RF_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
