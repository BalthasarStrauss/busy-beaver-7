(* CTL7D_5178.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5178) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_00 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LG_1LB0RG_0LE1LF_0LA0LF_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RG_1RB0LG_0RE1RF_0RA0RF_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_0LF0LE_0LB1LD_0RG0LA_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_0RF0RE_0RB1RD_0LG0RA_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RE_0LF0LC_1LF0RG_0RA0LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LE_0RF0RC_1RF0LG_0LA0RG_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_0LF1LD_1RB0RG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_0RF1RD_1LB0LG_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0LF0LE_0LG1LD_1RB0RE_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LA_0RF0RE_0RG1RD_1LB0LE_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_05 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LG_1LE1LA_0LE1LF_0LA0LF_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RG_1RE1RA_0RE1RF_0RA0RF_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RE0LD_1LE1LC_1LA0RA_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LE0RD_1RE1RC_1RA0LA_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_0LG0LE_1RD0RF_0LC---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_0RG0RE_1LD0LF_0RC---_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LF0LE_1LF1LD_0RG0RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RF0RE_1RF1RD_0LG0LD_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1RF0LE_1RF1LD_1RF1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1LF0RE_1LF1RD_1LF1RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_10 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0LD_1LG1RE_0RD0RF_1RA1RC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0RD_1RG1LE_0LD0LF_1LA1LC_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_11 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LB1RD_1RE---_1LF1RC_0LA0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LA_0RB1LD_1LE---_1RF1LC_0RA0RG_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_12 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RD1RC_1LE1RG_0LA0LF_1RE1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LA_1LD1LC_1RE1LG_0RA0RF_1LE1RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_13 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LD1LB_1RE0RG_0RF1RA_1RG---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_0RD1RB_1LE0LG_0LF1LA_1LG---_1RB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_14 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LD_0LE0RG_1LF1RE_1RA0LA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RD_0RE0LG_1RF1LE_1LA0RA_1LF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_15 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RD_0LE---_1LA1LF_0LA0LG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LD_0RE---_1RA1RF_0RA0RG_1LF1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_16 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RF_0LE0LD_0LF0LB_0RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LF_0RE0RD_0RF0RB_0LA0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5178_17 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA0RA_0LG1LE_1RC1LF_0LD1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA0LA_0RG1RE_1LC1RF_0RD1RA_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5178_18 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD0RA_0RE---_0LF1LA_1LD1LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD0LA_0LE---_0RF1RA_1RD1RG_1LC1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_19 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD0LA_1RE1LB_---1RF_1RC0RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD0RA_1LE1RB_---1LF_1LC0LD_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_20 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RA_1LE0LE_0LG0RF_---1LC_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0LA_1RE0RE_0RG0LF_---1RC_1RB0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_21 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RB1RD_1LE1RA_---0LF_1LG1LD_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0LC_1LB1LD_1RE1LA_---0RF_1RG1RD_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_22 : ~halts (TM_from_str "1RB0LA_1LC0LB_1LD0RB_0RE0LA_1RC1RF_0RB1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_1RD0LB_0LE0RA_1LC1LF_0LB1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_23 : ~halts (TM_from_str "1RB0LA_1LC0LB_1LD0RB_0RE0LB_1RC1RF_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_1RD0LB_0LE0RB_1LC1LF_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5178_24 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RE0LD_1RC---_0RE0RF_1LG0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1LE0RD_1LC---_0LE0LF_1RG0RC_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
