(* CTL7D_5782.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5782) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_00 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RE_1LB0LC_1RC0LG_0LE0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LE_1RB0RC_1LC0RG_0RE0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_01 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RG_1RE---_1LA1RC_0RC0LG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LG_1LE---_1RA1LC_0LC0RG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_02 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RE_1LB0LF_1LD1RC_0LA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0LE_1RB0RF_1RD1LC_0RA1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LB1RD_1RC0LA_0RE1LD_1RG0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RB1LD_1LC0RA_0LE1RD_1LG0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_04 : ~halts (TM_from_str "1RB1LF_0RC0LF_0RD0RF_1RE1RG_1LA1RA_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_0LD0LF_1LE1LG_1RA1LA_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_05 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA---_1LE1RE_0LB1RA_0RG0LF_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA---_1RE1LE_0RB1LA_0LG0RF_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD1RC_1LE0LF_1LD0RC_1LA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD1LC_1RE0RF_1RD0LC_1RA0LD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_07 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE0LD_0LB1LG_0RA1RE_0RE---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE0RD_0RB1RG_0LA1LE_0LE---_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE0RB_1LC0LA_1LD1RC_1LG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE0LB_1RC0RA_1RD1LC_1RG0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RG_1LE0LA_1LA---_0RB0LD_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD1LG_1RE0RA_1RA---_0LB0RD_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_10 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RC_1LA1LE_0RB0LD_0LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LC_1RA1RE_0LB0RD_0RG0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB1RE_1LC1LB_---0RF_1RG0LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB1LE_1RC1RB_---0LF_1LG0RD_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_12 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD---_1LB0RE_1RF0RD_0RC0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD---_1RB0LE_1LF0LD_0LC0RA_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_13 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD---_1LB0RE_1RF0RD_0RC0LA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD---_1RB0LE_1LF0LD_0LC0RA_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_14 : ~halts (TM_from_str "1RB1LG_0LC0RA_---0RD_1LE1RD_1LF1LB_1RC0RC_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_---0LD_1RE1LD_1RF1RB_1LC0LC_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_15 : ~halts (TM_from_str "1RB1LG_0LC1RA_0LE1LD_0LB0LF_1RF---_0RF1LA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0RE1RD_0RB0RF_1LF---_0LF1RA_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_16 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LB---_1LB0LG_1LD1RC_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LF_1RB---_1RB0RG_1RD1LC_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_17 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1RC_1LE0LF_1LD0RC_1LA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1LC_1RE0RF_1RD0LC_1RA0LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_18 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD0RE_0LD1RB_1RF0RC_0RB0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD0LE_0RD1LB_1LF0LC_0LB0RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_19 : ~halts (TM_from_str "1RB1LG_1LC0LE_0RE1RD_---1RE_1RF0RC_1LA0LF_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0LE1LD_---1LE_1LF0LC_1RA0RF_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_20 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_21 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_1RE1LC_0LC1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RF0RD_1LE0LA_1LE1RC_0RC1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_22 : ~halts (TM_from_str "1RB1LG_1LC1LA_0LC1RD_1RB1RE_1RF---_0RB0RF_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_0RC1LD_1LB1LE_1LF---_0LB0LF_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_23 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LD_1RC1LE_1LF0LC_1LA0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RD_1LC1RE_1RF0RC_1RA0LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5782_24 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD1LC_0RE1LA_0LA0RD_0RD1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD1RC_0LE1RA_0RA0LD_0LD1LD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
