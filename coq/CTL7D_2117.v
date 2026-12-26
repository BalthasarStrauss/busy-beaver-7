(* CTL7D_2117.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2117) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2117_00 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1RG_1RF0LE_1LD0LC_0RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD1LG_1LF0RE_1RD0RC_0LA0LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_01 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD1RF_1LE1RB_1LA0LB_1RG---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD1LF_1RE1LB_1RA0RB_1LG---_1LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0LG_---1LE_0LA0LF_1LA1LE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0RG_---1RE_0RA0RF_1RA1RE_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1LG_1LA1LE_1LF0LD_1LD0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1RG_1RA1RE_1RF0RD_1RD0RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD0RE_1RG1LC_0LE0LF_1LD---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_0RD0LE_1LG1RC_0RE0RF_1RD---_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_05 : ~halts (TM_from_str "1RB0RC_0LC---_1LD0LB_0LE1LD_1RF0LF_0RG0LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD0RB_0RE1RD_1LF0RF_0LG0RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_06 : ~halts (TM_from_str "1RB0RC_0LC---_1LD0RB_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD0LB_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_07 : ~halts (TM_from_str "1RB0RC_0LC0RF_0RA0LD_1LE0LF_0LC1LE_1RG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_0LA0RD_1RE0RF_0RC1RE_1LG1RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_08 : ~halts (TM_from_str "1RB0RC_0LC1RF_1LD1RC_1RE0LD_1LE1LB_---1RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1RD1LC_1LE0RD_1RE1RB_---1LG_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_09 : ~halts (TM_from_str "1RB0RC_0RC0LG_0LD1RF_1LD1LE_1LB0LA_1RE0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_0RD1LF_1RD1RE_1RB0RA_1LE0LF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_10 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD1RG_1LE1LE_1LF0LD_0LA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD1LG_1RE1RE_1RF0RD_0RA1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_11 : ~halts (TM_from_str "1RB0RC_1LA---_1RA0LD_1RE0LG_0RF0RC_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LA0RD_1LE0RG_0LF0LC_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_12 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RE0LD_1LC0LC_0RG0RF_1RE0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LE0RD_1RC0RC_0LG0LF_1LE0LB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_13 : ~halts (TM_from_str "1RB0RC_1LA0RD_---0LD_1RE0RA_1LF0RG_1LA0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_---0RD_1LE0LA_1RF0LG_1RA0RG_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_14 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LB_1RE1RA_1RG0RF_0RD1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RB_1LE1LA_1LG0LF_0LD1RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_15 : ~halts (TM_from_str "1RB0RC_1LC---_1LF1RD_0RC0LE_---1RC_0LA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RF1LD_0LC0RE_---1LC_0RA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_16 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB1LE_1RE0RF_1RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB1RE_1LE0LF_1LC1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_17 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LF1LD_1LE0LA_1RD0LB_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RF1RD_1RE0RA_1LD0RB_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_18 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1RA_1LF0LE_1RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1LA_1RF0RE_1LB0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_19 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LG_0LE1RF_1RA---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RG_0RE1LF_1LA---_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_20 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LD1LB_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1RD1RB_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_21 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_1LE0RF_---0LC_1RG0LF_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LA0RB_1RE0LF_---0RC_1LG0RF_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_22 : ~halts (TM_from_str "1RB0RC_1LC1LG_0RE1LD_0LB1LC_---1RF_1RA0LB_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0LE1RD_0RB1RC_---1LF_1LA0RB_1LE1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_23 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD0LC_1LA0LG_---0RF_0RA1RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD0RC_1RA0RG_---0LF_0LA1LB_1RB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2117_24 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LE0LD_1RC0LC_1RG1LF_1RG1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1RE0RD_1LC0RC_1LG1RF_1LG1LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
