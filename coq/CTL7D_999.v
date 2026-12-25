(* CTL7D_999.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 999) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1LB1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1RB1RC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1RE1RG_1LA1LF_1LB1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1LE1LG_1RA1RF_1RB1RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD1RA_1RE0LA_1RF1LB_1RG---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD1LA_1LE0RA_1LF1RB_1LG---_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1LE0LF_0LA1LE_0LG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1RE0RF_0RA1RE_0RG0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1LE0LF_0LA1LE_1LG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1RE0RF_0RA1RE_1RG0LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1LE0LF_0LA1LE_1LG0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1RE0RF_0RA1RE_1RG0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1RE0LF_0LA1LE_0LG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1LE0RF_0RA1RE_0RG0LA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD0RE_1RE0LF_0LA1LE_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD0LE_1LE0RF_0RA1RE_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RG_1RB0RG_0LA1LF_1LE0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD1LG_1LB0LG_0RA1RF_1RE0LE_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RG_1RB0RG_0LA1LF_1RE1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1RD1LG_1LB0LG_0RA1RF_1LE1RE_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0LC_0LE0RF_1LC1LE_---1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0RC_0RE0LF_1RC1RE_---1LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0RF_1LB0LA_1RC0LF_0LG0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0LF_1RB0RA_1LC0RF_0RG0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RG_1LB0RE_1LD1LF_0RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LG_1RB0LE_1RD1RF_0LB---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_13 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RA_1RE0RG_0LA1LF_1LA1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LA_1LE0LG_0RA1RF_1RA1RE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0LE_1RE1RF_1LC1LB_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD0RE_1LE1LF_1RC1RB_0LC0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_15 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RG_1LE0LD_1RF1LA_---1RB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD1LG_1RE0RD_1LF1RA_---1LB_1LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_16 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD0RA_0RE0RF_1LF1RD_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_1RD0LA_0LE0LF_1RF1LD_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_17 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD1RC_0LE0RF_1LB1LF_1RA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LA_0LD1LC_0RE0LF_1RB1RF_1LA0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_18 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD0RE_0LA1LF_1LA0LG_1LD---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_0RD0LE_0RA1RF_1RA0RG_1RD---_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD1RE_0LA0LF_1RA1RF_0LB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_0RD1LE_0RA0RF_1LA1LF_0RB0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_20 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_0LE0LG_1LF0RE_1LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_0LD0LF_0RE0RG_1RF0LE_1RC0LA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_21 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RA_0LE0LE_1LF1LC_0LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC1LA_0RE0RE_1RF1RC_0RG---_1RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_22 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_0LA1RB_1LE1LF_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_0RA1LB_1RE1RF_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_23 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_1RA0LA_1LE1LF_0LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_1LA0RA_1RE1RF_0RG---_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_999_24 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RA_0LE---_1LF0LB_0LG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0LA_0RE---_1RF0RB_0RG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
