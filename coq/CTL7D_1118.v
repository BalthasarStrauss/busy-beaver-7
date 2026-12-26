(* CTL7D_1118.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1118) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_00 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_---1LA_1RF0LG_0LE0LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1RD1LC_---1RA_1LF0RG_0RE0RF_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_01 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_1LF1LA_1LC1LG_0RC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1RD1LC_1RF1RA_1RC1RG_0LC0LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_02 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA1RD_0RB0LE_0LF1LA_0LG0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA1LD_0LB0RE_0RF1RA_0RG0RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_03 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA1RD_0RB0LE_0LF1LA_0LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA1LD_0LB0RE_0RF1RA_0RG0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA1RD_0RB0LE_0LF1LA_1LG0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA1LD_0LB0RE_0RF1RA_1RG0RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_05 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RA1RD_0RB0LE_0LF1LA_1LG0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LA1LD_0LB0RE_0RF1RA_1RG0RA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_06 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB1RF_1LA0LE_---0LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1RA_1LB1LF_1RA0RE_---0RG_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_07 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RD1RC_1RE0LA_0LF1LA_1RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LD1LC_1LE0RA_0RF1RA_1LG1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_08 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RE0LD_1RA0LG_1RF1LA_1RD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LE0RD_1LA0RG_1LF1RA_1LD0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_09 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RG0LD_1LE0LC_1RF0RF_1RA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LG0RD_1RE0RC_1LF0LF_1LA1LF_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_10 : ~halts (TM_from_str "1RB1LE_1LC0RC_1RG0LD_1RE1LD_1RF1LC_0LB1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_1LG0RD_1LE1RD_1LF1RC_0RB1LB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_---1LA_0RA1LD_1RF1LG_1RG1RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_---1RA_0LA1RD_1LF1RG_1LG1LE_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_---1RB_1RE1RG_1LF0LE_1RC1LA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_---1LB_1LE1LG_1RF0RE_1LC1RA_1LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD0LC_1LA1RD_0LA0LF_0LG1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RD0RC_1RA1LD_0RA0RF_0RG1RB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD0LC_1LA1RD_0LF0LA_---1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RD0RC_1RA1LD_0RF0RA_---1LG_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_15 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD0LC_1LA1RD_1RD1LF_0LD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RD0RC_1RA1LD_1LD1RF_0RD1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_16 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LD1LC_0RA1RA_---0LF_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RD1RC_0LA1LA_---0RF_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_17 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LF1RB_0LE0RA_0RB---_1LG0LE_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RF1LB_0RE0LA_0LB---_1RG0RE_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_18 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LF1RB_0LE0RA_0RB---_1LG1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RF1LB_0RE0LA_0LB---_1RG1RC_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_19 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_0LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_0RG0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_20 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_1LG0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_1RG0RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_21 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LF1LG_---0LC_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RF1RG_---0RC_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_22 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LF1LG_---0LC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RF1RG_---0RC_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_23 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LF1LG_---1RB_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RF1RG_---1LB_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1118_24 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF0LG_1RE0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF0RG_1LE0RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
