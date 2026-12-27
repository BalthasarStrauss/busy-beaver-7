(* CTL7D_5451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_0RD1LA_1RA1RA_1RB1LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_0LD1RA_1LA1LA_1LB1RG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA1LE_1RB1LG_0LC0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RD_1RA1RE_1LB1RG_0RC0LE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_1LA0RG_1RB1RE_0LC1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_1RA0LG_1LB1LE_0RC1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_0RD0RB_1LF1RE_1LC1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG1RD_0LD0LB_1RF1LE_1RC1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LB_0RB0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RB_0LB0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LB_1RD0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RB_1LD0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_0RB0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_0LB0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LG_0RB0LG_0LC0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RG_0LB0RG_0RC0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LG0LD_1RA1LE_0LF0LC_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RG0RD_1LA1RE_0RF0RC_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_09 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RB0LD_0LC1LE_0LA0LF_0LG0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LB0RD_0RC1RE_0RA0RF_0RG0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0LC0LG_1RC0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LD0RD_0LB1RE_0RC0RG_1LC0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RD1LA_1RE0RC_0LE1RA_0LB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LD1RA_1LE0LC_0RE1LA_0RB1RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0LD_1LA1RG_0RA1RD_1RE0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0RD_1RA1LG_0LA1LD_1LE0RC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_0RB1LG_1LA0RA_0RA0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RC_0LB1RG_1RA0LA_0LA0LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_14 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0LG_1LE1LD_1RA0LF_0LC0RB_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0RG_1RE1RD_1LA0RF_0RC0LB_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RG_0LE1LD_0RE0RB_1LA---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LG_0RE1RD_0LE0LB_1RA---_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RB_0LE0LG_---1LF_1RB0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LB_0RE0RG_---1RF_1LB0RD_1RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_0LG0LE_1LA0RE_0LC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0RE_0RG0RE_1RA0LE_0RC0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_18 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LE_1LE---_0RG1LA_0RD0LC_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RE_1RE---_0LG1RA_0LD0RC_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_19 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LD1LC_1RE0RC_---1RF_1RA1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RD1RC_1LE0LC_---1LF_1LA1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_20 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LE0RD_1LA0RF_0RA1LD_0RC0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1RE0LD_1RA0LF_0LA1RD_0LC0RB_1LE---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_21 : ~halts (TM_from_str "1RB0LG_0LC1RE_---1LD_1LE1LD_1RF1RA_1LE0RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_---1RD_1RE1RD_1LF1LA_1RE0LB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_22 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1RC_1RE0LF_1LF---_1RD1LB_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1LC_1LE0RF_1RF---_1LD1RB_0LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LC_0RE0RB_1RF---_1LG0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RC_0LE0LB_1LF---_1RG0LE_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5451_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_1LE1LC_---1LF_1RC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LA_1RE1RC_---1RF_1LC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
