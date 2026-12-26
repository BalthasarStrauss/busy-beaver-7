(* CTL7D_1674.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1674) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_00 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LA1LE_1LG0LF_0LC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RA1RE_1RG0RF_0RC0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_01 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RD0LC_0LE1LE_1RF---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LD0RC_0RE1RE_1LF---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RF0LD_1LA1LE_1LG0LF_1RB0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LF0RD_1RA1RE_1RG0RF_1LB0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_03 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LA0LD_1LC1LG_1RF0RA_---0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RA0RD_1RC1RG_1LF0LA_---0RG_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_04 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_0RB0LG_0RF1RA_0RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD1RC_0LB0RG_0LF1LA_0LA0RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_05 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_0RB1LF_1RC0RB_---1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD1RC_0LB1RF_1LC0LB_---1RG_0RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_06 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_0RE0LG_0RF1RA_0RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD1RC_0LE0RG_0LF1LA_0LA0RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LF0LD_1LE0RC_0RB0LD_1LG---_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RF0RD_1RE0LC_0LB0RD_1RG---_1RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_08 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RA1LD_1LE1LG_1LF0RA_1LB0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LA1RD_1RE1RG_1RF0LA_1RB0RF_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RB1LD_1LC1LF_0RA1RB_0LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LB1RD_1RC1RF_0LA1LB_0RG0RC_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_10 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LA0RB_0RG1LF_0LB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RA0LB_0LG1RF_0RB0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LA0RB_1RG1LF_0LB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RA0LB_1LG1RF_0RB0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LA0RB_1RG1LF_0LB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RA0LB_1LG1RF_0RB0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF1LD_1LA1LG_---0RB_1LD1LF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF1RD_1RA1RG_---0LB_1RD1RF_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_14 : ~halts (TM_from_str "1RB1RE_1LC1RB_---0LD_1RA1LD_0RG1RF_0RA1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_---0RD_1LA1RD_0LG1LF_0LA1RG_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_15 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LD0LC_0RE1LC_1LF---_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RD0RC_0LE1RC_1RF---_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_16 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_0RE1LF_1RD0LC_1LG1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_0LE1RF_1LD0RC_1RG1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_0RE1LF_1RD0LC_1LG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_0LE1RF_1LD0RC_1RG1RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_1LB1LG_1RF1LE_0RA0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_1RB1RG_1LF1RE_0LA0RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_19 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_1LB1LG_1RF1LE_0RA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_1RB1RG_1LF1RE_0LA1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_20 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RF0LD_1RA1LD_---0RB_0LA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LF0RD_1LA1RD_---0LB_0RA0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LB0LC_---0RF_1LB0RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RB0RC_---0LF_1RB0LG_0LE0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_22 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LB0LC_---0RF_1LB0RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RB0RC_---0LF_1RB0LG_0LE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LB0LC_0LB0LF_0RG0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RB0RC_0RB0RF_0LG0LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1674_24 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LB0LC_1LC0LF_0RG0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RB0RC_1RC0RF_0LG0LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
