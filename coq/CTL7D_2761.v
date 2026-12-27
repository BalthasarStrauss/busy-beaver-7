(* CTL7D_2761.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2761) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_00 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RF0LD_1LE0LC_1RC---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LF0RD_1RE0RC_1LC---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LC_1LE0RB_1RA0RA_0LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD0RC_1RE0LB_1LA0LA_0RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2761_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LD_1RA1LD_1LF0RA_0RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RD0RD_1LA1RD_1RF0LA_0LG1RC_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RB0LD_1LE0LC_0RF1RA_1LD1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LB0RD_1RE0RC_0LF1LA_1RD1LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_04 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RA_1RE0LD_0LA0RG_1LE1LC_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LA_1LE0RD_0RA0LG_1RE1RC_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_05 : ~halts (TM_from_str "1RB1LF_1RC0LB_0LD0RG_---1LE_1RF1LA_0RB1LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0RD0LG_---1RE_1LF1RA_0LB1RC_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_0RE---_1LF1LG_0RG0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LF_0LE---_1RF1RG_0LG0RE_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_07 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LA_1RD0LE_1LC0RA_1LF0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0RA_1LD0RE_1RC0LA_1RF0RG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LC_1LE1RD_0RE1LA_1LG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD0RC_1RE1LD_0LE1RA_1RG0RE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_11 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1RG_1RE0RF_1LB0LD_0LA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1LG_1LE0LF_1RB0RD_0RA0RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_1LG0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_1RG0RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_13 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1RB_0LE1LD_1LB0LA_---0RD_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD1LB_0RE1RD_1RB0RA_---0LD_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_14 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RG_0RE1LD_1LF1RA_0LA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0LG_0LE1RD_1RF1LA_0RA0RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_15 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LB0LG_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0RB0RG_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_16 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RA_0LE0LD_0RF0LA_1RF0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LA_0RE0RD_0LF0RA_1LF0LC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_17 : ~halts (TM_from_str "1RB1LG_0LC0LB_0RE1LD_0LB0LA_1RE1LF_1RA0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_0LE1RD_0RB0RA_1LE1RF_1LA0LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_18 : ~halts (TM_from_str "1RB1LG_0LC1LC_1LE1RD_1RE---_1RF0LG_1RC0RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RC_1RE1LD_1LE---_1LF0RG_1LC0LE_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_19 : ~halts (TM_from_str "1RB1LG_0LC1RC_1RF1LD_1LA0LE_---1LC_1RB0RA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LC_1LF1RD_1RA0RE_---1RC_1LB0LA_0RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_20 : ~halts (TM_from_str "1RB1LG_0RC---_1LD---_0RE1LG_1LF1RD_0LA0LC_0LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD---_0LE1RG_1RF1LD_0RA0RC_0RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_21 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LC0LD_1LE0LA_1LA1RE_---1RB_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RC0RD_1RE0RA_1RA1LE_---1LB_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_22 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0LD_1LE0RF_1RF0LB_0RC0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0RD_1RE0LF_1LF0RB_0LC0LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_23 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RD0LB_1LB1RE_1RD0RB_1LB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0LD0RB_1RB1LE_1LD0LB_1RB0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2761_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1RD_1RA0LE_1RC0LF_1LE0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA1LD_1LA0RE_1LC0RF_1RE0LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
