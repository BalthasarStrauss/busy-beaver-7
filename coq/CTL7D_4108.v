(* CTL7D_4108.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4108) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_00 : ~halts (TM_from_str "1RB1RE_0LC0LF_0LE1LD_0LC1LF_1RA1LG_1RA1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_0RE1RD_0RC1RF_1LA1RG_1LA1RB_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_01 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RA0LD_1RE1LC_1RF0RG_1LD0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LA0RD_1LE1RC_1LF0LG_1RD0RG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_02 : ~halts (TM_from_str "1RB1RE_0LC0RC_1RA1RD_1LE1RB_---1LF_1LB0LG_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LC_1LA1LD_1RE1LB_---1RF_1RB0RG_1RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_03 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LC_0RE1RD_0LF1RG_0LG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RC_0LE1LD_0RF1LG_0RG---_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_04 : ~halts (TM_from_str "1RB1RE_0LC1LF_0LD1LC_0RE0RF_1RF---_0RG1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_0RD1RC_0LE0LF_1LF---_0LG1LG_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_05 : ~halts (TM_from_str "1RB1RE_0RC---_0LD1LC_1LE1LD_1RG1RF_1RA0LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0RD1RC_1RE1RD_1LG1LF_1LA0RC_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_06 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1LG_1LA1RF_---0RD_1LC1RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD1RG_1RA1LF_---0LD_1RC1LG_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LE0LD_1RF1LC_1RE---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0RE0RD_1LF1RC_1LE---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_08 : ~halts (TM_from_str "1RB1RE_0RC1RD_1RD0LC_1LE1RG_1RA0LF_1LC1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1LD0RC_1RE1LG_1LA0RF_1RC1RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_09 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LD_1RA0RF_0RA0RF_1LG0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_0RD1RD_1LA0LF_0LA0LF_1RG0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_10 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LG_1RD0RA_1LF1RF_---0LD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_0RD1RG_1LD0LA_1RF1LF_---0RD_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_11 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LD_1RA0LG_1LE0RF_1LG0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD1RD_1LA0RG_1RE0LF_1RG0LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_12 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_1LC1LD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_1RC1RD_1LF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1LE0RC_0RB1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1RE0LC_0LB1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_14 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RE1LD_1LC0LC_0RG1RF_0RA1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LE1RD_1RC0RC_0LG1LF_0LA1RA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_15 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LF0LD_0LE1LC_1RA1LG_1LE0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0RF0RD_0RE1RC_1LA1RG_1RE0RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_1LA0LG_0LF0LB_1RG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0RD_1RA0RG_0RF0RB_1LG0LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE1RB_1RA1LF_0LD0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE1LB_1LA1RF_0RD0RB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_0LF0RF_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_0RF0LF_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_20 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LB_1RE0LC_1RF0RD_0RG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD0RB_1LE0RC_1LF0LD_0LG1LA_0RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0RE_1LG1RF_0RC---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0LE_1RG1LF_0LC---_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_22 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0RF_0RC1LG_---1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0LF_0LC1RG_---1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4108_23 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1RC_1RE0LD_0RB0RC_1RG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1LC_1LE0RD_0LB0LC_1LG1RC_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4108_24 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LD_1LB0LA_0RA0RG_---0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RD_1RB0RA_0LA0LG_---0RG_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
