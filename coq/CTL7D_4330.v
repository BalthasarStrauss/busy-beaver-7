(* CTL7D_4330.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4330) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_00 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RE0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LE0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_01 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0RA_1LE0LA_1LB1RE_---0LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0LA_1RE0RA_1RB1LE_---0RG_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_02 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0RA_0LE1LD_1RB0LB_0RC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0LA_0RE1RD_1LB0RB_0LC0LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_03 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RG1RE_0RE1RF_1LA1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RA_0LG1LE_0LE1LF_1RA1LD_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_0RE1RF_1LA1RE_0LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_0LE1LF_1RA1LE_0RG0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_05 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LA_1RA0LG_1RF1LD_1RB0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RA_1LA0RG_1LF1RD_1LB0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_06 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LD1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RD1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0LF_0RE0LD_1LF0LA_1LA1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0RF_0LE0RD_1RF0RA_1RA1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LA_1RE1RF_1RB1RD_0LC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RA_1LE1LF_1LB1LD_0RC0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0RE_1RF1LE_---0RG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA0LE_1LF1RE_---0LG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE0LF_0RG0RB_0LD0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE0RF_0LG0LB_0RD0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_11 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE0RG_---1RF_0LA0RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1LE0LG_---1LF_0RA0LG_0LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RE0LE_1LG1RF_0RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LE0RE_1RG1LF_0LG---_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_13 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD0LA_0RE1RB_1RF1RB_---1RD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD0RA_0LE1LB_1LF1LB_---1LD_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_---1RA_0RA0LF_0LG1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_---1LA_0LA0RF_0RG1RG_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_15 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LD0RB_1LE0LE_1LA1LF_1LE0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0RD0LB_1RE0RE_1RA1RF_1RE0RG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_16 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LE_1LA0LC_1RF0LC_1RE0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RE_1RA0RC_1LF0RC_1LE0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_17 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD0RG_0RE0LF_1LF1RA_1LD1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1LD0LG_0LE0RF_1RF1LA_1RD1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_18 : ~halts (TM_from_str "1RB1LD_0LC0LE_---1LD_1LA0LA_0RC1RF_0RF1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RE_---1RD_1RA0RA_0LC1LF_0LF1LG_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_19 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_20 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD0RC_1LE0LG_0LD0LF_1RF1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD0LC_1RE0RG_0RD0RF_1LF1LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_21 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LG0RE_---1RF_0RB1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RG0LE_---1LF_0LB1LA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_22 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_0RF1RA_---0RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_0LF1LA_---0LG_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_23 : ~halts (TM_from_str "1RB1LD_1LC1LA_0RE0RB_1LC0LB_---1RF_1RG0RE_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0LE0LB_1RC0RB_---1LF_1LG0LE_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4330_24 : ~halts (TM_from_str "1RB1LD_1LC1LB_---0LD_1LE0LA_0RF1LF_1LA1RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---0RD_1RE0RA_0LF1RF_1RA1LG_0LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
