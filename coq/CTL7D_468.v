(* CTL7D_468.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 468) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_00 : ~halts (TM_from_str "1RB0LG_0LB1LC_1LA1RD_0RE0LD_0RF---_1RC0RC_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1RA1LD_0LE0RD_0LF---_1LC0LC_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_01 : ~halts (TM_from_str "1RB0LG_0LB1RC_1LD0RD_1RE1LA_1RF1LC_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1RD0LD_1LE1RA_1LF1RC_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_02 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD---_0RE0RB_1RF1RA_1LG1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1LD---_0LE0LB_1LF1LA_1RG1RG_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_03 : ~halts (TM_from_str "1RB0LG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_04 : ~halts (TM_from_str "1RB0LG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_05 : ~halts (TM_from_str "1RB0LG_0LC---_0RE1RD_1RC1RA_1LF1RC_0LA0LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_0LE1LD_1LC1LA_1RF1LC_0RA0RF_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_06 : ~halts (TM_from_str "1RB0LG_0LC---_1LA1LD_1RE1LD_1LF0RD_1RD0LC_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RA1RD_1LE1RD_1RF0LD_1LD0RC_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_07 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RD_1RE0RG_1LF0RA_1RC1LA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RD1LD_1LE0LG_1RF0LA_1LC1RA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_08 : ~halts (TM_from_str "1RB0LG_0LC---_1LE0LD_0RB0RG_1RF1LE_1RC1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE0RD_0LB0LG_1LF1RE_1LC1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_09 : ~halts (TM_from_str "1RB0LG_0LC---_1LF1RD_1RE1RC_1LC0RG_0LG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RF1LD_1LE1LC_1RC0LG_0RG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_10 : ~halts (TM_from_str "1RB0LG_0LC---_1RA1RD_1LE1RC_1LF0LF_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LA1LD_1RE1LC_1RF0RF_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_11 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1LE0RC_0RA1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LD1RC_1RE0LC_0LA1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_12 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1LE0RC_1RC0LF_1LA1LC_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LD1RC_1RE0LC_1LC0RF_1RA1RC_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_13 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1RD_1RE0RG_1LF0RA_1RC1LA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LE1LD_1LE0LG_1RF0LA_1LC1RA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_14 : ~halts (TM_from_str "1RB0LG_0LC---_1RF0RD_0LE1RG_1RC1LA_1LE0RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF0LD_0RE1LG_1LC1RA_1RE0LA_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_15 : ~halts (TM_from_str "1RB0LG_0LC---_1RF0RD_1RE0RA_1RC0RE_1LG0LF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF0LD_1LE0LA_1LC0LE_1RG0RF_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_16 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_0LE0LA_0RC0LF_1RA1RE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_0RE0RA_0LC0RF_1LA1LE_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_17 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_0RE0RG_1LC0LD_1RE1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_0LE0LG_1RC0RD_1LE1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_18 : ~halts (TM_from_str "1RB0LG_0LC0LA_1LB0RD_1RE---_0RB1RF_1RE0RC_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1RB0LD_1LE---_0LB1LF_1LE0LC_1LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_19 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RC1RD_0RE---_1RF1RA_1LA0LE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1LC1LD_0LE---_1LF1LA_1RA0RE_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_20 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RC1RD_0RE---_1RF1RA_1LA1RB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1LC1LD_0LE---_1LF1LA_1RA1LB_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_21 : ~halts (TM_from_str "1RB0LG_0LC0LB_0RE1LD_0LB0LA_1RE1LF_1RA0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_0LE1RD_0RB0RA_1LE1RF_1LA0LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_22 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RC0RD_1RE1RB_0RF0RD_1RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LC0LD_1LE1LB_0LF0LD_1LG---_1RG1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_23 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RC1LD_1RE1LG_1RF0RE_1RA0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LC1RD_1LE1RG_1LF0LE_1LA0LC_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_468_24 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RC1LD_1RE1LG_1RF0RE_1RA1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LC1RD_1LE1RG_1LF0LE_1LA1LE_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
