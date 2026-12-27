(* CTL7D_2791.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2791) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0RD0RC_1RE0LE_1LE0LF_0LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_0LD0LC_1LE0RE_1RE0RF_0RG---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RG_0LE0LA_0LF1LE_---0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LG_0RE0RA_0RF1RE_---0RG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_02 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0LA_1RE0LG_0LC1RD_1LC1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0RA_1LE0RG_0RC1LD_1RC1LF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_03 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF0LB_1LA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF0RB_1RA1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_04 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RD_1RE1LD_---1RF_1RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LD_1LE1RD_---1LF_1LC0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_05 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1LF1LG_1RE1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1RF1RG_1LE1RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_06 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LE1LG_---1RF_0LA0LD_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RE1RG_---1LF_0RA0RD_0RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_07 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE0LG_0LA0LF_1LC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE0RG_0RA0RF_1RC0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_08 : ~halts (TM_from_str "1RB1LA_1LC0LB_1RE0LD_1RC1RA_1LD0RF_1RG1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RB_1LE0RD_1LC1LA_1RD0LF_1LG1RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_09 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0LC_0LA1RF_---1LB_0LF1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1LD0RC_0RA1LF_---1RB_0RF1LG_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0RD_1LG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0LD_1RG0RD_1LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LA0RE_---1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RA0LE_---1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB1LE_1LF0LC_0RB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0LB1RE_1RF0RC_0LB0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LE0LD_1LB0LG_1LA---_0RG1RB_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RE0RD_1RB0RG_1RA---_0LG1LB_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_14 : ~halts (TM_from_str "1RB1LA_1LC1LF_---0LD_1RE0LG_0RF1LA_1LD1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_---0RD_1LE0RG_0LF1RA_1RD1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_15 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA1RD_0RB0LE_---0RC_0RC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA1LD_0LB0RE_---0LC_0LC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_16 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LF1RD_0RC0LE_---1RC_1RA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RF1LD_0LC0RE_---1LC_1LA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_17 : ~halts (TM_from_str "1RB1LA_1LC1RB_---1LD_0LE1LG_1RF1LE_0RB1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_---1RD_0RE1RG_1LF1RE_0LB1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_18 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD0LB_0RA1LE_1LG0LF_---0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RD0RB_0LA1RE_1RG0RF_---0LG_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2791_19 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1LF0LE_0RF1LD_0LG1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LC_1RF0RE_0LF1RD_0RG1RB_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_20 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1LG0LF_1LA1LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_---0RE_1RG0RF_1RA1RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_21 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1LE0LD_1RA0LD_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1RE0RD_1LA0RD_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_22 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RF_1LE0LD_0LA1RF_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1LF_1RE0RD_0RA1LF_1RG0LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_23 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0LD_1LE0LA_0LF---_1LG1LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0RD_1RE0RA_0RF---_1RG1RF_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2791_24 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LG_---0LE_1LF1LF_1LG0LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0RG_---0RE_1RF1RF_1RG0RD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
