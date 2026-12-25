(* CTL7D_403.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 403) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_00 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD0RF_1RE0LG_1LA0RA_1LE1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD0LF_1LE0RG_1RA0LA_1RE1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_01 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD1RA_1LD1LE_1LA1LC_---0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD1LA_1RD1RE_1RA1RC_---0RG_1LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_02 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD1RE_1LD0LE_1RA0RA_0RG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD1LE_1RD0RE_1LA0LA_0LG0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_03 : ~halts (TM_from_str "1RB0LF_0RC1RF_0RD1RE_1RE0LG_1LA0RA_1LE1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_0LD1LE_1LE0RG_1RA0LA_1RE1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_04 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RA_0LE0LD_1LF0LC_1RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LA_0RE0RD_1RF0RC_1LB1LG_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_05 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RD_0LE0RC_0RA0LC_1LF1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD1LD_0RE0LC_0LA0RC_1RF1LG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_06 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RG_1LE0RB_1LA1RE_0RC0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD1LG_1RE0LB_1RA1LE_0LC0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_07 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LA_0RE0RF_1LC1LE_1LG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD0RA_0LE0LF_1RC1RE_1RG0RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_08 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_0RE---_1LF1RB_1LA0LA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_0LE---_1RF1LB_1RA0RA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_09 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD---_0RE1LE_1LF1RB_1LA0LA_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD---_0LE1RE_1RF1LB_1RA0RA_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0LC_1RE---_1LA0RA_1LE0LB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD0RC_1LE---_1RA0LA_1RE0RB_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_11 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1LB---_1LA0RA_1LE0LB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1RB---_1RA0LA_1RE0RB_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_12 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1LB---_1LA0RA_1LE0LB_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1RB---_1RA0LA_1RE0RB_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_13 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1RE---_1LA0RA_1LE0LB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1LE---_1RA0LA_1RE0RB_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_14 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1RE---_1LA0RA_1LE0LB_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1LE---_1RA0LA_1RE0RB_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_15 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1RE_1RE---_1LA0RA_1LE0LB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD1LE_1LE---_1RA0LA_1RE0RB_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_16 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD---_0LE1LF_1LF1LD_0RB1LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD---_0RE1RF_1RF1RD_0LB1RE_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_17 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD---_1LE1LA_1RF0RA_1LD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD---_1RE1RA_1LF0LA_1RD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_18 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LA_0LE1RG_1RA1LE_---1LC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0RA_0RE1LG_1LA1RE_---1RC_1LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_19 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RF_0RE1LA_0LA1RF_1LE1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LF_0LE1RA_0RA1LF_1RE1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_20 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RF_1RE1LA_0LA1RF_1LE1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LF_1LE1RA_0RA1LF_1RE1LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_21 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RB_0RE1RB_---1RF_1LA1LF_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1LB_0LE1LB_---1LF_1RA1RF_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_22 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RC_1LE1LF_1RA0LC_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1LC_1RE1RF_1LA0RC_1RC0RE_---1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_23 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RC_1LE1LF_1RA0LC_1RC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1LC_1RE1RF_1LA0RC_1LC0RE_---1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_403_24 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_1LE1LA_1RF0RA_1LD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD---_1RE1RA_1LF0LA_1RD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
