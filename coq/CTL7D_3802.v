(* CTL7D_3802.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3802) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1RE_1LB0LA_1RF0RD_0LD1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1LE_1RB0RA_1LF0LD_0RD1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_01 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_1LF0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_1RF0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_02 : ~halts (TM_from_str "1RB1RB_1LC0LD_---0LD_1LE0LG_1RF1LE_1LG0RE_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RD_---0RD_1RE0RG_1LF1RE_1RG0LE_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_03 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_1RB0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_1LB0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_04 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_1RE0LB_0RF0RF_1RA1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD1RC_1LE0RB_0LF0LF_1LA1RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RB1LD_0LE0LC_1RA0LF_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LB1RD_0RE0RC_1LA0RF_0LB0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_06 : ~halts (TM_from_str "1RB1RB_1RC1RD_1RD---_1LE0RA_1RG0LF_1LG0LE_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1LD---_1RE0LA_1LG0RF_1RG0RE_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_07 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1LE_1LB0LC_1LC1RF_1RA0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD1RE_1RB0RC_1RC1LF_1LA0LE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_08 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LC_0LE1RD_1LF0RG_1LC1LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RC_0RE1LD_1RF0LG_1RC1RF_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_09 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD0RE_1RB1LC_1RA0LF_0LG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD0LE_1LB1RC_1LA0RF_0RG---_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_10 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD---_1RE1LE_1LF0RG_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD---_1LE1RE_1RF0LG_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_11 : ~halts (TM_from_str "1RB1RC_0LA0RD_1RD1RG_1LE0LC_0LF0LE_1RF1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_1LD1LG_1RE0RC_0RF0RE_1LF1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_12 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD0LE_1RE0LA_1LF0RC_1LB1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_0LD0RE_1LE0RA_1RF0LC_1RB1RE_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_13 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE0LG_1LF1RD_1RA0LE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE0RG_1RF1LD_1LA0RE_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_14 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0LD_0LE0RF_0RC1LD_1RG0LD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0RD_0RE0LF_0LC1RD_1LG0RD_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_15 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1RE0LG_1LF0RA_1LD1LF_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1LE0RG_1RF0LA_1RD1RF_0RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_16 : ~halts (TM_from_str "1RB1RC_0RC0LA_1LD0RG_0LE0LF_0RG1LA_0LD---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_1RD0LG_0RE0RF_0LG1RA_0RD---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_17 : ~halts (TM_from_str "1RB1RC_0RC0LA_1RD0RF_1LE0LD_---0LF_0LG0LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RA_1LD0LF_1RE0RD_---0RF_0RG0RB_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_18 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LA0RE_1LE1RB_---0LF_1LG0RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LD_1RA0LE_1RE1LB_---0RF_1RG0LG_0LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_19 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LC1LD_1LE0LA_1RB0LD_0RB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RC1RD_1RE0RA_1LB0RD_0LB1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_20 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB0RF_---1LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB0LF_---1RD_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_21 : ~halts (TM_from_str "1RB1RC_1LA0LD_1LD1RC_---1LE_0LF1LB_1RG1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_1RD1LC_---1RE_0RF1RB_1LG1RF_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_22 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LD0RD_1LE1RF_0RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1RD0LD_1RE1LF_0LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_23 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RD1LD_---0LE_1LB1LE_1LE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LD1RD_---0RE_1RB1RE_1RE0LG_1LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3802_24 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG1RD_1LE1RA_0RC1LF_0LB0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_0LG1LD_1RE1LA_0LC1RF_0RB0RE_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
