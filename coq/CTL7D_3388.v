(* CTL7D_3388.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3388) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_1LA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_1RA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF1RG_0LG0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF1LG_0RG0LB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LC0RA_1RE---_1RF1LG_1LE1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RC0LA_1LE---_1LF1RG_1RE1LF_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_03 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_0LE1LC_1RA1LF_---0LG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_0RE1RC_1LA1RF_---0RG_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1RB1RF_0RD1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1LB1LF_0LD1RG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1LE_1LA0LA_1RB1RF_1RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1RE_1RA0RA_1LB1LF_1LD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA---_0LE0LE_1LA0LG_1RA0RC_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA---_0RE0RE_1RA0RG_1LA0LC_1RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RD_1LA0LE_1LF0LD_0LC0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LD_1RA0RE_1RF0RD_0RC0LA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LA_1RB1RC_1RE1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1LE0RA_1LB1LC_1LE1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA1RF_1LB0LE_1RA0LA_0RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1RA1LF_1RB0RE_1LA0RA_0LG---_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_10 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD1RE_1LA0LA_0RF0LF_1LA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD1LE_1RA0RA_0LF0RF_1RA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_11 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD1RE_1LA0LA_0RF0RA_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD1LE_1RA0RA_0LF0LA_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_12 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RF_0LG1RE_0RC---_0RB1LB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LF_0RG1LE_0LC---_0LB1RB_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB1RC_1RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB1LC_1LE0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0LF_1LA0LE_1LD1LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0RF_1RA0RE_1RD1RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RA_1LA0LE_1RE1LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD0LA_1RA0RE_1LE1RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_16 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_1LE1LD_1RF0LD_---0RC_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LE_1RE1RD_1LF0RD_---0LC_0LB1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_17 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LE1RG_1RF0LA_1RB1LG_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1LC_1LD---_1RE1LG_1LF0RA_1LB1RG_0RG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_18 : ~halts (TM_from_str "1RB0LE_0LC---_1LD0RB_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1RD0LB_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_19 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RD1LC_1LB0RC_0RA1LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LD1RC_1RB0LC_0LA1RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_20 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LE0RD_0RC1LB_1LF0LG_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_1RE0LD_0LC1RB_1RF0RG_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_21 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LE1RD_1RC---_1LF1LA_1RA0RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RE1LD_1LC---_1RF1RA_1LA0LA_1RG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_22 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RG_1LE1LA_0RF1LD_1LG1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LG_1RE1RA_0LF1RD_1RG1LF_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_23 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD0LA_1RE1RF_1LB1RA_1LC1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD0RA_1LE1LF_1RB1LA_1RC1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3388_24 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RA_1LA0RB_1LF---_1LA1LD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LA_1RA0LB_1RF---_1RA1RD_0LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
