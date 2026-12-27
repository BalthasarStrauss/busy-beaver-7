(* CTL7D_2689.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2689) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_00 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RD1LC_1LE0RE_1RF0LC_---0RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LD1RC_1RE0LE_1LF0RC_---0LG_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_01 : ~halts (TM_from_str "1RB1LD_1RC0LB_1RD0RG_1RE1LF_0LA1RA_1RG1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1LD0LG_1LE1RF_0RA1LA_1LG1RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_0RB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_0LB1RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LD1RF_1LA0LE_1RA0LC_1LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RD1LF_1RA0RE_1LA0RC_1RD0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0LG1LE_0LA0LF_---1LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LC_0RG1RE_0RA0RF_---1RD_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_0RF0LF_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_0LF0RF_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RF_---0LE_0LF1LA_0RG0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LF_---0RE_0RF1RA_0LG0RF_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_0RF0LA_0RF1RB_1RC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_0LF0RA_0LF1LB_1LC0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_0LE1LB_1LB1LE_0LF1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LF_0RE1RB_1RB1RE_0RF1LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_09 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0LA_1RF0RE_0RG0LC_0RA1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0RA_1LF0LE_0LG0RC_0LA1LD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0LA_0LF0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0RA_0RF0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_11 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LA_1RF0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RA_1LF0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_12 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LB_0LG0RF_---1LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RB_0RG0LF_---1RE_1RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_13 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RA_0LG1LC_---1LF_0RF0RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LA_0RG1RC_---1RF_0LF0LA_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_14 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RD_0RE0LE_1LC0LF_1RD0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LD_0LE0RE_1RC0RF_1LD0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_15 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_0LG1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_0RG1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1LC_---0RB_1RF1RE_1LG1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1RC_---0LB_1LF1LE_1RG1LA_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_17 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD---_1RE0LG_0LB0RA_1LA0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD---_1LE0RG_0RB0LA_1RA0LA_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_18 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RF0RD_1RE0RA_1LA0LG_1RC0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LF0LD_1LE0LA_1RA0RG_1LC0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_19 : ~halts (TM_from_str "1RB1LE_0LC1RC_0RD1LA_1RE1LD_1LF0RF_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_0LD1RA_1LE1RD_1RF0LF_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_20 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RD_1RB1RC_---1LF_1LG0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LD_1LB1LC_---1RF_1RG0RF_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_21 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RG_1LA1LF_0LB1LA_1RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LG_1RA1RF_0RB1RA_1LB1LF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_22 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0RF_1LA1RG_0LA0RF_0LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD0LF_1RA1LG_0RA0LF_0RA0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_23 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0RF_1LA1RG_0LA0RF_0LA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD0LF_1RA1LG_0RA0LF_0RA0RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2689_24 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0LA_1LE0LF_1LA0LD_0LG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0RA_1RE0RF_1RA0RD_0RG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
