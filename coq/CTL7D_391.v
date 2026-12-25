(* CTL7D_391.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 391) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_00 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LA_1RE0LC_1RF0RG_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1RA_1LE0RC_1LF0LG_1RC1RF_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_01 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD1LC_1RE0RA_---0RF_0LG0RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_1RD1RC_1LE0LA_---0LF_0RG0LC_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_1LA0LA_1RD0LA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1RE1LG_1RA0RA_1LD0RA_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1RE1LD_1RF0RA_0LG1LE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD---_1LE1RD_1LF0LA_0RG1RE_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD0RG_0RB1LE_1LF1RE_1RD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1RD0LG_0LB1RE_1RF1LE_1LD1RA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_05 : ~halts (TM_from_str "1RB0LF_0LC---_0LA1LD_1LE1RE_0RF0RA_0RG1RD_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0RA1RD_1RE1LE_0LF0LA_0LG1LD_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_06 : ~halts (TM_from_str "1RB0LF_0LC---_0RA1LD_1LE1RG_1LC1RA_0RG0LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0LA1RD_1RE1LG_1RC1LA_0LG0RB_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_07 : ~halts (TM_from_str "1RB0LF_0LC---_0RD1RD_1RE1LF_0LD1RC_1LA1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0LD1LD_1LE1RF_0RD1LC_1RA1RG_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_08 : ~halts (TM_from_str "1RB0LF_0LC---_0RG1RD_1LE0RG_1LC1LF_0LE0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0LG1LD_1RE0LG_1RC1RF_0RE0RA_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_09 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_0LC0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RE0RD_0RC0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_10 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_0RB0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RE0RD_0LB0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_11 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_1LE0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RE0RD_1RE0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_12 : ~halts (TM_from_str "1RB0LF_0LC0LA_---1LD_1RE1LD_1LF0RD_0RA1LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_---1RD_1LE1RD_1RF0LD_0LA1RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_13 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RE1RD_1RC0RG_1LB0RE_1RE1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1LE1LD_1LC0LG_1RB0LE_1LE1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_14 : ~halts (TM_from_str "1RB0LF_0LC0LB_1LF0LD_1RE1LA_0RC1RG_1LD1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RB_1RF0RD_1LE1RA_0LC1LG_1RD1RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_15 : ~halts (TM_from_str "1RB0LF_0LC0LB_1RC1RD_1RE0RG_1LA---_1RB1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RB_1LC1LD_1LE0LG_1RA---_1LB1RF_0RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_16 : ~halts (TM_from_str "1RB0LF_0LC0LD_1RE1LD_1RC1LB_1RF1LF_---0RG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RD_1LE1RD_1LC1RB_1LF1RF_---0LG_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_391_17 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LE1LD_0RE0LB_1RF1RA_1LA1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RG_1RE1RD_0LE0RB_1LF1LA_1RA1LD_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_18 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1RD_1LC0RD_1LA1LE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1LD_1RC0LD_1RA1RE_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_19 : ~halts (TM_from_str "1RB0LF_0LC0RA_0LE1RD_1LC0RD_1LA1LE_1RA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_0RE1LD_1RC0LD_1RA1RE_1LA0RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_20 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1LG_1LA1LC_1RA1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1RG_1RA1RC_1LA1LD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_21 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0LC_1RC0RG_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0RC_1LC0LG_0LB0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_22 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0LC_1RC0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0RC_1LC0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_23 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE1RE_1RC0RG_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE1LE_1LC0LG_0LB0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_391_24 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1LB_1LE0LF_1RB0RC_1LG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1RB_1RE0RF_1LB0LC_1RG---_1LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
