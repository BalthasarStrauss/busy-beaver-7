(* CTL7D_5989.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5989) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LF1LD_0RA1RB_1RF0LC_1RG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RF1RD_0LA1LB_1LF0RC_1LG1LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RF0LD_0LE1LD_0RC1LG_0LF1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LF0RD_0RE1RD_0LC1RG_0RF1LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_02 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LG1LD_0RB---_1LF0RA_1RG1LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_0RG1RD_0LB---_1RF0LA_1LG1RC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_03 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1RD_0RB1LB_1LF0LF_0RG1LE_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_---1LD_0LB1RB_1RF0RF_0LG1RE_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_04 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1RD_0RB1RE_1LF0LF_0RG1LE_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_---1LD_0LB1LE_1RF0RF_0LG1RE_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_05 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF0RF_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_0LF0LF_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LA1LD_1LE0LC_1RF0RB_---1RA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RA1RD_1RE0RC_1LF0LB_---1LA_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_07 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_0LF0RA_0RC0RB_0LG0LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LC_0RF0LA_0LC0LB_0RG0RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_08 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_1RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD1LA_1RB1RE_0LF0LB_1LD1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD1LA_1RB1RE_0LF0LB_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_10 : ~halts (TM_from_str "1RB1RE_1RC1LD_1RD0LE_0LD1LC_0RF0LB_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1LD0RE_0RD1RC_0LF0RB_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_11 : ~halts (TM_from_str "1RB1RF_0LC1LB_1RB1LD_1LE0LG_0RF1LG_1RA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1LB1RD_1RE0RG_0LF1RG_1LA0RE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_12 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD---_0LD1LE_0LE1RA_1LF0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RF_1LD---_0RD1RE_0RE1LA_1RF0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_13 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1LE_0LC---_0RA1LG_1RA0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD1RE_0RC---_0LA1RG_1LA0RB_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_14 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LD1RC_0LB1LG_0RA0RC_1RA---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1RD1LC_0RB1RG_0LA0LC_1LA---_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_15 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_0RE1LD_1LA1RE_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_0LE1RD_1RA1LE_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_16 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD1RD_0LG1RE_1LB0RF_1LE0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD1LD_0RG1LE_1RB0LF_1RE0LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_17 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RD1LD_1LE0RG_0RF0LD_---1RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_1LD1RD_1RE0LG_0LF0RD_---1LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_18 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD0LC_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_19 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RG0LD_0LE0LE_1RF0LC_0RA---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LG0RD_0RE0RE_1LF0RC_0LA---_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_20 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB---_1RA0LE_1LA0LG_1RB1LE_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RB---_1LA0RE_1RA0RG_1LB1RE_0LG1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_21 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0LA_1LE0LD_0LA0LD_0RG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0RA_1RE0RD_0RA0RD_0LG---_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_22 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RA_0LE1LD_0RB1LE_1RC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LA_0RE1RD_0LB1RE_1LC0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_23 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RC1LD_0LB1LB_1LC0RF_---1LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LC1RD_0RB1RB_1RC0LF_---1RG_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5989_24 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE0LD_0LF0LE_0RF0LA_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE0RD_0RF0RE_0LF0RA_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
