(* CTL7D_2505.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2505) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_00 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0RA_1RE---_0LF1LC_1LG0RF_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1LD0LA_1LE---_0RF1RC_1RG0LF_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_01 : ~halts (TM_from_str "1RB0RG_1RC0RB_0LD0LG_1LD1LE_0LF0LF_1RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_0RD0RG_1RD1RE_0RF0RF_1LA1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_02 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0LC_1RF1RE_1LC---_0RG0LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD0RC_1LF1LE_1RC---_0LG0RG_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2505_03 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD1LD_1RE1LC_0RE1RF_1RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD1RD_1LE1RC_0LE1LF_1LA0RC_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_04 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RA_1LE0RF_1LG0LD_0LD---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LA_1RE0LF_1RG0RD_0RD---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_05 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LF_1RG0RE_---1RF_1LC0LC_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RF_1LG0LE_---1LF_1RC0RC_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_07 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1LD_1RE1LF_0LB0RF_1RG1LB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---1RD_1LE1RF_0RB0LF_1LG1RB_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_08 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_1LC0RD_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_1RC0LD_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_09 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1LC_1LA0RC_---1LF_1RD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD1RC_1RA0LC_---1RF_1LD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2505_10 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0LA_1LD0LE_1RA0LF_1LG0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0RA_1RD0RE_1LA0RF_1RG0RA_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_11 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA0LE_1LF0RG_---0LB_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA0RE_1RF0LG_---0RB_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_12 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD---_1RE0LE_0LA1RG_0RG0LF_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD---_1LE0RE_0RA1LG_0LG0RF_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_13 : ~halts (TM_from_str "1RB1LA_1LA0LC_---0LD_0RE0LB_1LF0RG_1LD1LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0RC_---0RD_0LE0RB_1RF0LG_1RD1RG_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_1RE0LF_0LC1LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_1LE0RF_0RC1RG_1RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_1LF0LG_0RE1LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_1RF0RG_0LE1RA_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LC0LE_1LG0LF_---1LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RC0RE_1RG0RF_---1RC_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LF1RF_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RF1LF_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LG_---1LF_1LC0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RG_---1RF_1RC0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE0LF_0LF1RC_1LA0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE0RF_0RF1LC_1RA0RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_20 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_21 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_22 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA1LC_1LE1RD_1LF0LA_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA1RC_1RE1LD_1RF0RA_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_23 : ~halts (TM_from_str "1RB1LA_1LC1LE_1RA1LD_0RB1LF_0RE1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RE_1LA1RD_0LB1RF_0LE1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2505_24 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LA0LD_1RE0RF_1RC1LG_1RE0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1RA0RD_1LE0LF_1LC1RG_1LE0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
