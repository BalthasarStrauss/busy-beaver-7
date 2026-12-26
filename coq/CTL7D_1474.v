(* CTL7D_1474.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1474) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_00 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA1LD_0LF1RE_0RD0LD_0LC1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0LA1RD_0RF1LE_0LD0RD_0RC1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_01 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA1LD_0LF1RE_0RD0RD_0LC1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0LA1RD_0RF1LE_0LD0LD_0RC1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_02 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA1LD_0LF1RE_1LA0RD_0LC1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0LA1RD_0RF1LE_1RA0LD_0RC1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_03 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RE1LD_0RF0LC_1RA1LF_0LB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LE1RD_0LF0RC_1LA1RF_0RB0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RE1LD_0RF0LC_1RA1LG_---0LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LE1RD_0LF0RC_1LA1RG_---0RB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_05 : ~halts (TM_from_str "1RB1RC_1LA1LA_0RG0RD_1LE1RA_1LF1LA_1RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RA_0LG0LD_1RE1LA_1RF1RA_1LA0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_06 : ~halts (TM_from_str "1RB1RC_1LA1LA_0RG0RD_1LE1RA_1LF1LA_1RD0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RA_0LG0LD_1RE1LA_1RF1RA_1LD0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_07 : ~halts (TM_from_str "1RB1RC_1LA1LB_---1LD_1LF0LE_1LF0LC_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_---1RD_1RF0RE_1RF0RC_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_08 : ~halts (TM_from_str "1RB1RC_1LA1LB_0RD1RD_1RE1RA_1LF---_1LG0LF_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_0LD1LD_1LE1LA_1RF---_1RG0RF_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_09 : ~halts (TM_from_str "1RB1RC_1LA1LB_0RG1RD_1LE0RA_1RE1LF_0LA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_0LG1LD_1RE0LA_1LE1RF_0RA0RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_10 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RE1LB_1LC1LF_0LA1RE_0LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_0LE1RB_1RC1RF_0RA1LE_0RD0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_11 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RB1LD_---0RE_0RA1LF_0LG1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LB1RD_---0LE_0LA1RF_0RG1RF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_12 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RB1LD_---0RE_0RA1LF_0LG1LF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LB1RD_---0LE_0LA1RF_0RG1RF_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_13 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RB1LD_---0RE_0RA1LF_0LG1RB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LB1RD_---0LE_0LA1RF_0RG1LB_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_14 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG1LD_---0RB_0LF1LE_1RC0LC_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LG1RD_---0LB_0RF1RE_1LC0RC_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_15 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG1LD_---0RE_0LF1LE_1RC0LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LG1RD_---0LE_0RF1RE_1LC0RC_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_16 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RG1LD_---0RE_0LF1LE_1RC0LC_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LG1RD_---0LE_0RF1RE_1LC0RC_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_17 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_1RC1LD_0LF0LG_---0RB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_1LC1RD_0RF0RG_---0LB_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_18 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LD0RC_0RA0LE_1LF1LG_0LD1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1RD0LC_0LA0RE_1RF1RG_0RD1LF_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_19 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RE0LD_---0RE_1LF0RA_0LG1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1LE0RD_---0LE_1RF0LA_0RG1RF_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_20 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RF1LD_1RA0LB_1LA1LC_---1RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1LF1RD_1LA0RB_1RA1RC_---1LG_1RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_21 : ~halts (TM_from_str "1RB1RC_1LA1LE_1RG1LD_---0RB_0LF0RF_1RC0LC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1LG1RD_---0LB_0RF0LF_1LC0RC_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_22 : ~halts (TM_from_str "1RB1RC_1LA1LF_0LE0LD_---0LE_1LF1LC_0RG1LE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0RE0RD_---0RE_1RF1RC_0LG1RE_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_23 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RC0LC_0RA0LG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LC0RC_0LA0RG_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1474_24 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1LD_---0LE_1RF0LC_0RA1LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1RD_---0RE_1LF0RC_0LA1RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
