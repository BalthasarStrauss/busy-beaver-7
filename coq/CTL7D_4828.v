(* CTL7D_4828.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4828) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_00 : ~halts (TM_from_str "1RB1LE_1LC0LB_1LD1LC_1RE0LD_1RA1RF_---1RG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1RD1RC_1LE0RD_1LA1LF_---1LG_1RF0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_01 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RA1LD_1LE0LG_1RF1LB_1LB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LA1RD_1RE0RG_1LF1RB_1RB1LD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4828_02 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RG1RD_1RC0LA_0LF0RC_1LD0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LG1LD_1LC0RA_0RF0LC_1RD0RB_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_03 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RF1LD_1LE---_1RF1RB_1LB0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LF1RD_1RE---_1LF1LB_1RB0LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LE_1LA1LB_1RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RE_1RA1RB_1LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0LE_1LA1LG_1RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0RE_1RA1RG_1LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_0LE0RG_1LA1LB_1RA1RB_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_0RE0LG_1RA1RB_1LA1LB_1LG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RF1RD_0LG0LA_0LC1LD_1LA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LF1LD_0RG0RA_0RC1RD_1RA1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG0LD_0LE0LE_1LA1LB_0LC1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG0RD_0RE0RE_1RA1RB_0RC1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG0LD_0LE0LE_1LA1LB_1RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG0RD_0RE0RE_1RA1RB_1LA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1RE1LG_1LB1RE_0RA1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1LE1RG_1RB1LE_0LA1LB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_11 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RF0RE_1LA0LA_---1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LF0LE_1RA0RA_---1LG_1RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_12 : ~halts (TM_from_str "1RB1LE_1LC1RE_---1LD_1LE1LG_1RF0LD_1RD0RA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_---1RD_1RE1RG_1LF0RD_1LD0LA_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RE1LD_0LB0RB_1LG0RC_0RE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LE1RD_0RB0LB_1RG0LC_0LE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_14 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LE_0LF0LA_1LG0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LB_---1RE_0RF0RA_1RG0LA_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_15 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RB_---1LE_0LF0LA_1LG0RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LB_---1RE_0RF0RA_1RG0LA_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_16 : ~halts (TM_from_str "1RB1LE_1RC0LB_0LD0RF_1LE1LD_1LB0LG_---0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_0RD0LF_1RE1RD_1RB0RG_---0LA_0RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_17 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RE_0LB0LA_1LF0RB_1LG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LE_0RB0RA_1RF0LB_1RG0LF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_0RD1RB_1LD0LE_1LA0LA_0RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0LD1LB_1RD0RE_1RA0RA_0LG1RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LF_---0LA_1LA0LG_1LG1RB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1RF_---0RA_1RA0RG_1RG1LB_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_20 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_1LE0LD_0LF0LA_1LB1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LA_1RE0RD_0RF0RA_1RB1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_21 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_0RG0LA_0LF1RG_1RB1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_0LG0RA_0RF1LG_1LB1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_22 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_0RG0LA_0LF1RG_1RF1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_0LG0RA_0RF1LG_1LF1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_23 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RB_---1LA_1RA0RC_0LG1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LB_---1RA_1LA0LC_0RG1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4828_24 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0LF_1RA1LD_0LC0LA_0LG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0RF_1LA1RD_0RC0RA_0RG0LD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
