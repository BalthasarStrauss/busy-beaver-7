(* CTL7D_2708.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2708) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2708_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LB0RB_1LA0LF_1LB1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RB0LB_1RA0RF_1RB1RC_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LE---_1LA0LF_1LE0RB_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RE---_1RA0RF_1RE0LB_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RG_1LA1RC_0LA0LF_1LE1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1LD1LG_1RA1LC_0RA0RF_1RE1RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_03 : ~halts (TM_from_str "1RB0LE_1RC0RE_0RD---_1RE0LB_1LF1RA_1LG1RG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_0LD---_1LE0RB_1RF1LA_1RG1LG_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0LF_0RC1LB_1RF0LC_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0RF_0LC1RB_1LF0RC_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LA1LA_1LA0LA_0RD1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RA1RA_1RA0RA_0LD1LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RA1LA_1LA0LA_0LD1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0LA1RA_1RA0RA_0RD1LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_1RG1LA_1LA0LA_0RD0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RB_1LG1RA_1RA0RA_0LD0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LG_1RA1LA_1LA0LA_0LG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RG_1LA1RA_1RA0RA_0RG0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RG_1LA0LA_1RB1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LG_1RA0RA_1LB1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1LA0RC_1RF1LC_0RA---_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1RA0LC_1LF1RC_0LA---_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RC_0LE1LE_1LA0LD_1RB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LC_0RE1RE_1RA0RD_1LB1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RC_1RE0RB_1LA0LF_1LC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LC_1LE0LB_1RA0RF_1RC1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RD_0LE0RG_1RA1LA_0LD---_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LD_0RE0LG_1LA1RA_0RD---_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_14 : ~halts (TM_from_str "1RB0LF_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_15 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LD_1RE1LA_1RF1RF_1LG0LB_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RD_1LE1RA_1LF1LF_1RG0RB_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_16 : ~halts (TM_from_str "1RB0LF_0LC1LB_1RF1LD_0RE1RA_1LA0RB_0RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RB_1LF1RD_0LE1LA_1RA0LB_0LE1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_17 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA0LG_1RB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA0RG_1LB0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_18 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LD1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_0RD1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_19 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RF0LD_1RE1LC_0RF---_1LA0LC_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_1LF0RD_1LE1RC_0LF---_1RA0RC_0LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_20 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RE_1LE0RF_0LD1LF_0LG0RA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LE_1RE0LF_0RD1RF_0RG0LA_1LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_21 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD1RC_1LE1RA_1LB---_0RB1LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD1LC_1RE1LA_1RB---_0LB1RG_0RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_22 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RD_0RE0RG_1RF---_1LB1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0RD1LD_0LE0LG_1LF---_1RB1RF_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_0LE0LF_0LA1RF_1LA0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_0RE0RF_0RA1LF_1RA0RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2708_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LF_0LE1LA_1RC1LF_0LC---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RF_0RE1RA_1LC1RF_0RC---_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
