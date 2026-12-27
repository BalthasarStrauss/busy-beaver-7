(* CTL7D_2634.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2634) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_00 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LA1LC_0RE1RE_0RG1RF_0RB1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RA1RC_0LE1LE_0LG1LF_0LB1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_01 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD---_1RE0LA_1RB1RF_1LD1RG_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD---_1LE0RA_1LB1LF_1RD1LG_0RG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_02 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD0RE_1RC1LE_0RF1LA_0RG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD0LE_1LC1RE_0LF1RA_0LG1RA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1LD_1RE0LE_0RF1LA_1LC0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LG1RD_1LE0RE_0LF1RA_1RC0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1RE1LF_1RB1RD_0LG0LA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---1RD_1LE1RF_1LB1LD_0RG0RA_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_05 : ~halts (TM_from_str "1RB0LD_0LC1RA_1LD1LC_1LE0RF_1LA1LG_0RA---_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_1RD1RC_1RE0LF_1RA1RG_0LA---_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_06 : ~halts (TM_from_str "1RB0LD_0LC1RB_1RD0RC_1LE0RA_1LF1LD_1LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LB_1LD0LC_1RE0LA_1RF1RD_1RA0RG_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_07 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RG_1LE1LD_1RF1LE_0RA0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LG_1RE1RD_1LF1RE_0LA0RF_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_08 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LC1RD_1RE1LG_1LF1RA_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0RC1LD_1LE1RG_1RF1LA_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_09 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LB1RD_1RE1LG_1LF1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RB1LD_1LE1RG_1RF1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1RB0RF_1LG0LD_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1LB0LF_1RG0RD_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_1LE---_0LA1LF_1LG1RB_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LA_1RE---_0RA1RF_1RG1LB_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_12 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RG_1RE0LD_1RA1LE_1RD0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LG_1LE0RD_1LA1RE_1LD0RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2634_13 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RA_1LB1RG_1LF0RC_0RA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LA_1RB1LG_1RF0LC_0LA1RD_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_14 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1RD_0RE1LG_1LA0LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RB1LD_0LE1RG_1RA0RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_15 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RC_1LE0LG_---0LF_1LA0LA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LC_1RE0RG_---0RF_1RA0RA_1LG1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_16 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0LG_1LA1RE_1RF---_0RG0LC_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1LD0RG_1RA1LE_1LF---_0LG0RC_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_17 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_0LE1LF_---1RC_0LG1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_0RE1RF_---1LC_0RG1RA_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_18 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_0LE1LF_1LA1LE_0LG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_0RE1RF_1RA1RE_0RG1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_19 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0LF_1RE0LA_1RB1RG_1RB0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA0RF_1LE0RA_1LB1LG_1LB0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_20 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_1RB0RF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_1LB0LF_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_21 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LA_1LC0RG_---1RB_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA0RA_1RC0LG_---1LB_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_22 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LF---_0RG0RD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RF---_0LG0LD_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_23 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA1LC_0LF1RF_0LF0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA1RC_0RF1LF_0RF0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2634_24 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RG_1LA0LF_1RA1LF_0RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LG_1RA0RF_1LA1RF_0LA0RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
