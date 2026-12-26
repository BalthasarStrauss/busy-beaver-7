(* CTL7D_2072.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2072) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_00 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD1RG_1RE1LD_0LA0RF_1RB0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD1LG_1LE1RD_0RA0LF_1LB0RD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_01 : ~halts (TM_from_str "1RB1LA_1RC0RA_0RD1RC_1LE0LF_1LF1RD_1LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0LD1LC_1RE0RF_1RF1LD_1RA1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_02 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1RA0LE_1LD0LE_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1LA0RE_1RD0RE_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_03 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LC_1LE0RA_1LF0LG_0LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0RC_1RE0LA_1RF0RG_0RB0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_04 : ~halts (TM_from_str "1RB1LA_1RC0RD_1RD1RF_1LD0LE_1RA0LA_0RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1LD1LF_1RD0RE_1LA0RA_0LC1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1LC0LE_1RF0LB_0RG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1LE_1RC0RE_1LF0RB_0LG0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RG_---0LA_0LD0LF_1LB0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LG_---0RA_0RD0RF_1RB0LA_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2072_07 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RC1LD_1RE1LA_---1RF_1RG1RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LC1RD_1LE1RA_---1LF_1LG1LF_0RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2072_08 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RF1LD_1RE1LA_---1RF_1RG1RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LF1RD_1LE1RA_---1LF_1LG1LF_0RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2072_09 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RF1LD_0RE1LA_---1LC_1RG1RF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LF1RD_0LE1RA_---1RC_1LG1LF_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_10 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RF1RD_0RE0LA_0LF0RG_1LD---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_1LF1LD_0LE0RA_0RF0LG_1RD---_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LA_1LE1RG_1RF1LE_---1LA_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RA_1RE1LG_1LF1RE_---1RA_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_12 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LD_0RE1LG_1LA1RD_0LC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0RD_0LE1RG_1RA1LD_0RC1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_13 : ~halts (TM_from_str "1RB1LB_1LB1RC_---1LD_1LF0LE_1LF0LC_1RG1LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1LC_---1RD_1RF0RE_1RF0RC_1LG1RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2072_14 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LB_1LE1RE_---0RF_0LD1RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD1RB_1RE1LE_---0LF_0RD1LG_1RC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_15 : ~halts (TM_from_str "1RB1LB_1LC0LB_---0LD_1RE0LD_0RF0RG_1RA1RD_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_---0RD_1LE0RD_0LF0LG_1LA1LD_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_16 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0LB_1RE0RC_1RF1RC_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1LD0RB_1LE0LC_1LF1LC_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1RA_0LE1LD_1RF0LF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RD1LA_0RE1RD_1LF0RF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1RA_0LE1LD_1RF0LF_0RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RD1LA_0RE1RD_1LF0RF_0LB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_19 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RF0LD_0RE0LC_0LB0LB_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LF0RD_0LE0RC_0RB0RB_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_20 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LA0LC_0RA1RE_1RF0RD_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1RA0RC_0LA1LE_1LF0LD_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_21 : ~halts (TM_from_str "1RB1LB_1LC1LE_---0LD_1LA0LE_1RG1LF_1RG0LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_---0RD_1RA0RE_1LG1RF_1LG0RD_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_22 : ~halts (TM_from_str "1RB1LB_1LC1RC_1RE1LD_1LA0LA_0LG0RF_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_1LE1RD_1RA0RA_0RG0LF_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_23 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA0RF_0LE0LB_1RA1RC_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA0LF_0RE0RB_1LA1LC_1LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2072_24 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD1RE_1LE0LD_0RA1RG_0RG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_1RD1LE_1RE0RD_0LA1LG_0LG1RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
