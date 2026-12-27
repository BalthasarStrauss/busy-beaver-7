(* CTL7D_4279.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4279) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RF_1RE1LA_0LF1LF_0LD0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LF_1LE1RA_0RF1RF_0RD0RG_1LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_01 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1RA_1LB1LD_1RF1RE_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1LA_1RB1RD_1LF1LE_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD1RB_0LE1LA_1RC0LD_1LE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD1LB_0RE1RA_1LC0RD_1RE1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_03 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD0RE_1LB1LE_1LF0LA_1LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD0LE_1RB1RE_1RF0RA_1RA0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_04 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RF_1LE0LE_1LB0LF_1RB1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LF_1RE0RE_1RB0RF_1LB1LC_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_05 : ~halts (TM_from_str "1RB0RE_0RC1RA_0RD0RG_1LE0LG_0LF0LD_1LA---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0LD0LG_1RE0RG_0RF0RD_1RA---_0LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_06 : ~halts (TM_from_str "1RB0RE_1LC---_---0LD_1RE0LG_1LF1RG_0LA1RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_---0RD_1LE0RG_1RF1LG_0RA1LA_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_07 : ~halts (TM_from_str "1RB0RE_1LC---_0LD0LC_0LE0RC_0LF0RB_1RF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD0RC_0RE0LC_0RF0LB_1LF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_08 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LD_1RA0LG_0RC0RF_0LC1RC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RD_1LA0RG_0LC0LF_0RC1LC_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_09 : ~halts (TM_from_str "1RB0RE_1LC---_1LE1LD_0RA0RC_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE1RD_0LA0LC_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RG1LD_1RE1LF_1LD1RA_0LC0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LG1RD_1LE1RF_1RD1LA_0RC0LE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_11 : ~halts (TM_from_str "1RB0RE_1LC0LD_---0LD_1RE0LG_1LF1RG_0LA1RA_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_---0RD_1LE0RG_1RF1LG_0RA1LA_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA1LD_1LB0LC_0LA0RF_---0RC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA1RD_1RB0RC_0RA0LF_---0LC_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LD_0RE0LC_0LF---_1RA0LA_1RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD0RD_0LE0RC_0RF---_1LA0RA_1LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF0LD_1RB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF0RD_1LB1RC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_0LB0LC_1RF0RG_---0LG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_0RB0RC_1LF0LG_---0RG_1LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LC1LF_1LE1RA_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RC1RF_1RE1LA_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_17 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LA0LD_0LE1LG_0RC1RB_1RA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RA0RD_0RE1RG_0LC1LB_1LA1RF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RC1LD_0RE1LE_0LA0LF_0LC0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LC1RD_0LE1RE_0RA0RF_0RC0LA_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4279_19 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD0RE_1LE0RF_1LB1RE_1RG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD0LE_1RE0LF_1RB1LE_1LG1RE_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_20 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RA_1LE0RF_1LG0LD_0LD---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LA_1RE0LF_1RG0RD_0RD---_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_21 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD---_1LE0LF_1RG0LD_0LD1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1LD---_1RE0RF_1LG0RD_0RD1RD_1LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_22 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RF_1LA0LG_1LD1LD_0LE0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1LF_1RA0RG_1RD1RD_0RE0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_23 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_0LE1LE_1LC0RG_1LC1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_0RE1RE_1RC0LG_1RC1LF_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4279_24 : ~halts (TM_from_str "1RB0RF_0LC1LD_---0RD_1LE0LA_0LF0RB_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_---0LD_1RE0RA_0RF0LB_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
