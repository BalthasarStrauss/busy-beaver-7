(* CTL7D_5572.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5572) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_00 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LG0LD_1RE1LF_0RA---_1RG0LC_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RG0RD_1LE1RF_0LA---_1LG0RC_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5572_01 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RD0LC_0RE0RF_0LB1RF_0RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LD0RC_0LE0LF_0RB1LF_0LG---_1RA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_02 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RA1LD_1LA1LF_0RG0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LA1RD_1RA1RF_0LG0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_03 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_1RE0LE_1LF1LE_0RB0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_---0RD_1LE0RE_1RF1RE_0LB0LA_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_04 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0LA_1LE1LC_0RE0LF_0LG1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0RA_1RE1RC_0LE0RF_0RG1RB_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_05 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LC1LD_0RA0LE_0LB0LF_1LG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RC1RD_0LA0RE_0RB0RF_1RG1LD_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_06 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RE_0RB1LA_0LD1LF_0RC0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD0LE_0LB1RA_0RD1RF_0LC0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_07 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RC_1LE1LF_1LC0LA_0RG0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LC_1RE1RF_1RC0RA_0LG0RF_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_08 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0RD1LE_1RD1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0LD1RE_1LD1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_09 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RE_1RC1LA_1RF---_0RD0RG_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD0LE_1LC1RA_1LF---_0LD0LG_1RG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD0LB_0LE1RE_1LC1LF_1LF0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1LD0RB_0RE1LE_1RC1RF_1RF0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_11 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD1RA_1LB---_1LE0LF_0LD0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_1LD1LA_1RB---_1RE0RF_0RD0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_12 : ~halts (TM_from_str "1RB1RC_1LA---_0RF1LD_1RF0LE_0RC1LG_1RG1RD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0LF1RD_1LF0RE_0LC1RG_1LG1LD_1LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_13 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1LE0LD_0RB0LB_1LG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1RE0RD_0LB0RB_1RG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_14 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_---1RA_1RE1LG_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_---1LA_1LE1RG_0RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_15 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_---1RA_1RE1RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_---1LA_1LE1LG_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_16 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RC_1LF0LE_0RF1LE_0LD1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LC_1RF0RE_0LF1RE_0RD1LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_17 : ~halts (TM_from_str "1RB1RD_0LC1RA_0RF1LD_0LE1LE_0RC0LD_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LA_0LF1RD_0RE1RE_0LC0RD_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_18 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA1LF_---0RE_1RA1RF_1RE0LG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA1RF_---0LE_1LA1LF_1LE0RG_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_19 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1LD0RB_0RF0LE_0RG---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1RD0LB_0LF0RE_0LG---_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_20 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LG0LD_1RA1LE_0LF0LC_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RG0RD_1LA1RE_0RF0RC_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_21 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RB1LE_1LA0LF_0RF1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD---_1LB1RE_1RA0RF_0LF1RD_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_22 : ~halts (TM_from_str "1RB1RD_1RC1LA_0RD1RA_0LE0LD_0LF0RG_1LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RA_0LD1LA_0RE0RD_0RF0LG_1RG1RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_23 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB0RF_0RE0LB_1RB0RF_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB0LF_0LE0RB_1LB0LF_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5572_24 : ~halts (TM_from_str "1RB1RE_0LC1LF_1LB1LD_0RA---_1LC0RE_0LG0RA_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RF_1RB1RD_0LA---_1RC0LE_0RG0LA_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
