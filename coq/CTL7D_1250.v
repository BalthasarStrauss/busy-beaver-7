(* CTL7D_1250.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1250) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RA_1LG0RB_1LC0LF_1LE0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LA_1RG0LB_1RC0RF_1RE0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RG_1LA0LD_0RD0RA_1RB0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LG_1RA0RD_0LD0LA_1LB0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1RG_1LA1LD_0RB1RE_0LD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD1LG_1RA1RD_0LB1LE_0RD1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_0RE0LG_1LA0RA_1RD1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_0LE0RG_1RA0LA_1LD1RG_1RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_0RE0LG_1LA0RA_1RD1LG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_0LE0RG_1RA0LA_1LD1RG_1LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_1RE0LG_1LF0RA_0RF1LD_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_1LE0RG_1RF0LA_0LF1RD_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_06 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LD0RE_0LA1LD_1RA1LB_---1RG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RD0LE_0RA1RD_1LA1RB_---1LG_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_07 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RE_1LA0LC_1RB1LC_1LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LE_1RA0RC_1LB1RC_1RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_08 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0RE_1LA0LC_1RB1LC_1LC1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0LE_1RA0RC_1LB1RC_1RC1RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_09 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0RA_1LE0RG_---1LF_0RD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0LA_1RE0LG_---1RF_0LD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_10 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0RG_0LE0LA_1LA0LE_1LF1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0LG_0RE0RA_1RA0RE_1RF1RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_11 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE0RA_1LC1LF_0RG0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE0LA_1RC1RF_0LG0RC_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LC0RD_1RE0RB_1LA0LE_1RE0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RC0LD_1LE0LB_1RA0RE_1LE0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1RA_0RA1LE_---1RA_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1LA_0LA1RE_---1LA_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0LB_0LE0LD_1LA1LD_1RB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0RB_0RE0RD_1RA1RD_1LB0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0RF_0LE0LD_1LA1LD_1RB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0LF_0RE0RD_1RA1RD_1LB0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_16 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RA_1LE1RA_1LA---_1LG0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LA_1RE1LA_1RA---_1RG0LA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1RC_0LE0LD_1LA1LD_1RB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD1LC_0RE0RD_1RA1RD_1LB0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_18 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0LD_1LE0LD_1RA1LB_---0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0RD_1RE0RD_1LA1RB_---0LB_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RC_0LF1LE_1LB0LA_0RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LC_0RF1RE_1RB0RA_0LB0RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RC_0LG1LE_1LB0RA_0LA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0LC_0RG1RE_1RB0LA_0RA---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_21 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RA_0LE0LD_0RF0LA_1RF0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LA_0RE0RD_0LF0RA_1LF0LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_22 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RE_0RE0LC_1RA0RD_0LA1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LE_0LE0RC_1LA0LD_0RA1RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_23 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1250_24 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1LE1LD_0LF0LE_1RF0RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1RE1RD_0RF0RE_1LF0LG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
