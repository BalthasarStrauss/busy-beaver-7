(* CTL7D_6380.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6380) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_00 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1LG_1RF1LE_1LA0RF_1RE0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1RG_1LF1RE_1RA0LF_1LE0LC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE0RE_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE0LE_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RF_1RA1LE_0RF0LB_0RG0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LF_1LA1RE_0LF0RB_0LG0LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB1LE_1LA1LG_0LA0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RB1RE_1RA1RG_0RA0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_04 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0RB_1LB1LE_0RA1RF_---0RC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD0LB_1RB1RE_0LA1LF_---0LC_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LA_1RB0LF_0LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RA_1LB0RF_0RA1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_06 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RF_0LG0LE_0LC1LD_0RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LF_0RG0RE_0RC1RD_0LG---_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LE_0LC1RD_0LF0RB_1RB0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1RE_0RC1LD_0RF0LB_1LB0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RA_1LE1LF_0RG0LF_1LD0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD1LA_1RE1RF_0LG0RF_1RD0LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_09 : ~halts (TM_from_str "1RB0LF_0LC1LE_0LA1RD_1LB0RF_1RA0LD_1RG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_0RA1LD_1RB0LF_1LA0RD_1LG0LE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_10 : ~halts (TM_from_str "1RB0LF_0LC1RA_0LG0RD_1RE0RF_1LA---_0RB1LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_0RG0LD_1LE0LF_1RA---_0LB1RF_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LE0LA_0LA1RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_12 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LB0RD_1LA1RC_---1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RB0LD_1RA1LC_---1RG_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0RB_1LE---_0LE0RF_0LG0LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0LB_1RE---_0RE0LF_0RG0RC_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_14 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RF_0LE1LF_0RE1RC_1LA0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LF_0RE1RF_0LE1LC_1RA0LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_15 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF0LD_1RE0RA_0RE0LA_0LC1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RF0RD_1LE0LA_0LE0RA_0RC1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RD0LC_0RB0LB_0RF---_1RG1RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0LD0RC_0LB0RB_0LF---_1LG1LA_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_17 : ~halts (TM_from_str "1RB0LG_1LC1LB_0RD0LC_1RE0RG_1RF1RD_1RA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RB_0LD0RC_1LE0LG_1LF1LD_1LA1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RC_0RF0LE_1LA0LB_---1RC_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LC_0LF0RE_1RA0RB_---1LC_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE1RF_1RF0LG_1RB0RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE1LF_1LF0RG_1LB0LE_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_20 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RG_1RF---_0RC0RE_0LB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RC_1LF---_0LC0LE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LC_1RF---_0RC0RE_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RA1LD_0LE1LF_0LB1LE_---0LG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LA1RD_0RE1RF_0RB1RE_---0RG_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_23 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LE0RD_0RG0RA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RE0LD_0LG0LA_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6380_24 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RE1RE_0RB1LF_1RB0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LE1LE_0LB1RF_1LB0LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
