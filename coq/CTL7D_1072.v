(* CTL7D_1072.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1072) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_00 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RC_1RA0RG_---0LF_0RB0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LC_1LA0LG_---0RF_0LB0RG_1RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_01 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0LG_1LD0RE_1RC1LA_1LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0RG_1RD0LE_1LC1RA_1RE1RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_02 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0LG_1LD0RE_1RC1LA_1RE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0RG_1RD0LE_1LC1RA_1LE1RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_03 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LC_1LA0RC_1LB1RC_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1RC_1RA0LC_1RB1LC_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1LF_1LA0RB_1LA---_1LG0LA_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1RF_1RA0LB_1RA---_1RG0RA_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_05 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA---_1LF0LA_1LG1LF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_0RA---_1RF0RA_1RG1RF_0LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_06 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD1RA_0LA---_1RF0LA_1LG1LF_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD1LA_0RA---_1LF0RA_1RG1RF_0LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_0LD0RB_1LA---_0RE1LF_1LC1LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0RD0LB_1RA---_0LE1RF_1RC1RA_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD0LE_1LD1RE_1RC1LF_0LB1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD0RE_1RD1LE_1LC1RF_0RB1RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_1LE---_1LF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_1RE---_1RF0RA_1LA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_1LE---_1LF0RG_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_1RE---_1RF0LG_0RA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_1LE---_1RF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_1RE---_1LF0RA_1LA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_1LE---_1RF0RG_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_1RE---_1LF0LG_0RA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_1RE---_1RF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_1LE---_1LF0RA_1RB1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1072_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA1LC_0LB0RB_1RC0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA1RC_0RB0LB_1LC0LD_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_15 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RD_1LE0RA_1LA0LF_0LA---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LD_1RE0LA_1RA0RF_0RA---_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_16 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0LA---_1LF0LA_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0RA---_1RF0RA_0RA1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1072_17 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA---_1LF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA---_1RF0RA_1LA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1072_18 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA---_1LF0RG_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA---_1RF0LG_0RA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_19 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA---_1RF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA---_1LF0RA_1RB1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_20 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA0RA_1LF0LA_1LB1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA0LA_1RF0RA_1RB1RD_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1072_21 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE---_1RF0RG_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1LE---_1LF0LG_0RA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_22 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA0LB_0LF---_1LC0LD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA0RB_0RF---_1RC0RD_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_23 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA0LD_0LF---_1LC1RC_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA0RD_0RF---_1RC1LC_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1072_24 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA0LD_0LF---_1LC1RC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA0RD_0RF---_1RC1LC_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
