(* CTL7D_5833.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5833) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_00 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RE---_1LF0RG_0LE1RB_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LE---_1RF0LG_0RE1LB_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RA_0RE0LD_0RF---_0RB1LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LA_0LE0RD_0LF---_0LB1RF_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RA_0RE0RB_1RF---_1LA0LB_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LA_0LE0LB_1LF---_1RA0RB_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RA_0RE0RB_1RF---_1LG0LB_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LA_0LE0LB_1LF---_1RG0RB_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA1LB_---1RE_1RB1RF_0LF1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA1RB_---1LE_1LB1LF_0RF1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE0LD_0LE---_0RB0LG_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE0RD_0RE---_0LB0RG_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_06 : ~halts (TM_from_str "1RB0RD_1RC---_1LC0RA_1LE0RF_1RF0LG_1RD0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RC0LA_1RE0LF_1LF0RG_1LD0LC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD---_1RE0LB_1LF0LG_0RA0LE_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1LD---_1LE0RB_1RF0RG_0LA0RE_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_08 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE1LG_1LB1RE_1LD0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RC0RA_0LE1RG_1RB1LE_1RD0RB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_09 : ~halts (TM_from_str "1RB0RE_0LB1RC_1RD---_0RE0RA_1RF0RF_1LG1LD_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB1LC_1LD---_0LE0LA_1LF0LF_1RG1RD_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_10 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LE1LD_0LB1LD_0RA---_0RG1LB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RE1RD_0RB1RD_0LA---_0LG1RB_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_11 : ~halts (TM_from_str "1RB0RE_0LC1LB_0RD1LC_1RF1RE_1RD1LG_1LE0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RB_0LD1RC_1LF1LE_1LD1RG_1RE0RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_12 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LA_1RE0LD_1LF0RG_0LC1LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RA_1LE0RD_1RF0LG_0RC1RC_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_13 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LG_0LA0LC_0RF1LC_1LA1RF_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1RG_0RA0RC_0LF1RC_1RA1LF_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_14 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RC_0LE1LG_1LB1RF_0RB---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LC_0RE1RG_1RB1LF_0LB---_0RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_15 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RA_1LC1LA_0RF0RB_1LG---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LA_1RC1RA_0LF0LB_1RG---_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_16 : ~halts (TM_from_str "1RB0RE_0RC1LF_0RD1RC_1LE1LB_0LB0LE_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_0LD1LC_1RE1RB_0RB0RE_0RE0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_0RA1LA_0RB0LF_1LE1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RC_0LA1RA_0LB0RF_1RE1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_18 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RA_1LB0RA_1LF1RE_1LG0LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LA_1RB0LA_1RF1LE_1RG0RA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_19 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RA_1LE1RD_1RF1LE_---1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD1LA_1RE1LD_1LF1RE_---1LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_20 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1RB1LE_0RA1LF_0LG0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1LC_1LB1RE_0LA1RF_0RG0RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_21 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RE_0RA0LB_1RF0LA_---0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB0LE_0LA0RB_1LF0RA_---0LG_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_22 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1LA_1LD1LA_1RG0RB_0LD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1RA_1RD1RA_1LG0LB_0RD0LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_23 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LE0LD_0RE1LC_1LA1LG_1LB0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RE0RD_0LE1RC_1RA1RG_1RB0LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5833_24 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RB_0LD1RA_0LA---_1LG0RB_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0LB_0RD1LA_0RA---_1RG0LB_0RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
