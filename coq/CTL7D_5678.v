(* CTL7D_5678.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5678) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RD1LA_1RE0RF_0RC0LE_1RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LD1RA_1LE0LF_0LC0RE_1LG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_01 : ~halts (TM_from_str "1RB0LD_0LC1RA_---1LA_0RF1LE_1LF1LD_0LG1RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_---1RA_0LF1RE_1RF1RD_0RG1LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_02 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_1LF1LC_0RA---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LA1RA_0RG1RE_1RF1RC_0LA---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1LE_1LC1RE_1RA0RF_0RG0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD1RE_1RC1LE_1LA0LF_0LG0RC_0LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_04 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RA_1RE1RC_1LF0LA_0RB0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LA_1LE1LC_1RF0RA_0LB0RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_05 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LD1RB_1LE0LF_1RB0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RD1LB_1RE0RF_1LB0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_06 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE1RC_---1LF_1LA1RD_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE1LC_---1RF_1RA1LD_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LA0LB_1LE1RA_---1LF_1LG1RG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RA0RB_1RE1LA_---1RF_1RG1LG_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_08 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RG1LD_1LE---_1LF0RA_0LC0RB_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1LG1RD_1RE---_1RF0LA_0RC0LB_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_09 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_0LF1LC_0RB---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LA1RE_0RF1RC_0LB---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_10 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_1LF1LC_0LA---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LA1RE_1RF1RC_0RA---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_11 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_1LF1LC_0RA---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LA1RA_0RG1RE_1RF1RC_0LA---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0RE---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_1RF1RC_0LE---_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0RE---_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_1RF1RC_0LE---_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_14 : ~halts (TM_from_str "1RB0LD_1LC1RD_1RB1LA_1RF0LE_0RD1LE_0RG0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1LB1RA_1LF0RE_0LD1RE_0LG0LC_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_15 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF1LD_1LE0LC_0LC0LB_1RA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF1RD_1RE0RC_0RC0RB_1LA---_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_16 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RB0LE_0RF1LF_0RC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LB_0LB0RE_0LF1RF_0LC0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_17 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LG1LE_0RF0LA_1RA0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LE_0RG1RE_0LF0RA_1LA0LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1RG1RA_1LE0RF_---0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1LG1LA_1RE0LF_---0LC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LD1RA_1LE0RC_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LF_0RD1LA_1RE0LC_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LA0LC_1LE0RB_1RG1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RA0RC_1RE0LB_1LG1LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0RE0LE_1LG1LA_1LB0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0LE0RE_1RG1RA_1RB0LF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_22 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RC_0RD1RE_1LB0RF_1LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LC_0LD1LE_1RB0LF_1RG0RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0RB1LD_1LF0RF_1LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LE_0LB1RD_1RF0LF_1RG0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5678_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---1LE_0RB1LE_1LG0RG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LF_---1RE_0LB1RE_1RG0LG_0RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
