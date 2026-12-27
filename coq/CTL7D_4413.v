(* CTL7D_4413.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4413) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_00 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1LC_1LE0LE_1RF0LD_1RA0RE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RD1RC_1RE0RE_1LF0RD_1LA0LE_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4413_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LG_1LE0LD_0LG0LF_0RB0LD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RG_1RE0RD_0RG0RF_0LB0RD_0LG1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_02 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_0RB0LE_0LE1LF_1LA0LF_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_0LB0RE_0RE1RF_1RA0RF_1RB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_03 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LA_0LD1LE_0LA0LE_1LG0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RA_0RD1RE_0RA0RE_1RG0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_04 : ~halts (TM_from_str "1RB---_1LC0LD_1LA1LA_1LG1RE_0RE1RF_1LB0LC_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RA1RA_1RG1LE_0LE1LF_1RB0RC_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LG1RD_1LE0LD_1LA1RF_0RF0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RG1LD_1RE0RD_1RA1LF_0LF0LB_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0RA1LA_1LB1RF_0RG0LC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0LD_0LA1RA_1RB1LF_0LG0RC_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0LE1RE_1LF1RA_0LG0RD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0RE1LE_1RF1LA_0RG0LD_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RC0RD_0RF1RE_0RF1RA_1RG0RB_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LC0LD_0LF1LE_0LF1LA_1LG0LB_1RB0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_09 : ~halts (TM_from_str "1RB---_1LC0RE_0RG1RD_1LA0LD_1LF1LG_0LF1LD_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LG1LD_1RA0RD_1RF1RG_0RF1RD_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_10 : ~halts (TM_from_str "1RB---_1LC1RE_0RE1LD_1LA0LF_1LD0RB_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE1RD_1RA0RF_1RD0LB_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0RC_1LA0RF_1LG0LD_0RE0LC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0LC_1RA0LF_1RG0RD_0LE0RC_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_12 : ~halts (TM_from_str "1RB---_1LC1RF_1LA0LD_1LE1LD_1LF0LB_0RG1RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RA0RD_1RE1RD_1RF0RB_0LG1LG_1RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_13 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1RG1LE_0LA0LE_0RF1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1LG1RE_0RA0RE_0LF1LC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0LA0LE_1LG0LC_0RF1RC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_0RA0RE_1RG0RC_0LF1LC_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_15 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE1LE_0LA1RB_0LC1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE1RE_0RA1LB_0RC1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_16 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LD0LD_1RE---_0RE0RF_1LG0LC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RD0RD_1LE---_0LE0LF_1RG0RC_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_17 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RC0LD_1RE---_0RE1RF_1LG0LB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LC0RD_1LE---_0LE1LF_1RG0RB_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_18 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RD1LF_1LD0LE_0LF1LE_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_1LD1RF_1RD0RE_0RF1RE_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_19 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1LC_1LF0LE_0RG1RF_1RA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1LD1RC_1RF0RE_0LG1LF_1LA0RA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_20 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_1RE1LE_0LA0LE_0RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LF_1LE1RE_0RA0RE_0LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_21 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_0LD1LE_0LC---_0LC1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_0RD1RE_0RC---_0RC1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_22 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1LD_1RB1LG_1RG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LF_0RE1RD_1LB1RG_1LG1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_23 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RC1RD_1LA0RG_1RF1LF_0LA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LC1LD_1RA0LG_1LF1RF_0RA0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4413_24 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_1RG1LA_0LF1LE_1RF1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_1LG1RA_0RF1RE_1LF1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
