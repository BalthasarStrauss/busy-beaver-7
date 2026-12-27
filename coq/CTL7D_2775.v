(* CTL7D_2775.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2775) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1RD1LD_1LE1LG_0LA1LF_0LE0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1LD1RD_1RE1RG_0RA1RF_0RE0LB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_01 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD0LE_1LA0RG_1RA1LF_1LE1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD0RE_1RA0LG_1LA1RF_1RE1RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_02 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD1LE_0LC0RA_1LC0RF_0LA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1LD1RE_0RC0LA_1RC0LF_0RA1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_0RE0LF_1LA0RG_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD0RF_0LE0RF_1RA0LG_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_04 : ~halts (TM_from_str "1RB0LC_1LA0LE_1LD1LG_1LE0LC_0RF1RE_1LB1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_1RD1RG_1RE0RC_0LF1LE_1RB1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_05 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1LG_1LE---_1RF1RA_1RA0RE_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0LD1RG_1RE---_1LF1LA_1LA0LE_0RA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_06 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LC_1LE1RF_1RA0LE_1RG---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD0RC_1RE1LF_1LA0RE_1LG---_1LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB0LE_1RA1RG_1LF0LD_1RF0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RB0RE_1LA1LG_1RF0RD_1LF0LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RA0LE_1RA1RF_1LC0LA_0RG---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0LA0RE_1LA1LF_1RC0RA_0LG---_0RD1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_1LA1RD_1RB0RA_0LG1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RF_1RA1LD_1LB0LA_0RG1RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0RE1RF_---1RF_0RG1RB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0LE1LF_---1LF_0LG1LB_0RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1RG_0RE0LB_0LA1RF_0RA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RD1LG_0LE0RB_0RA1LF_0LA1LC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE0RE_1RF1RB_0LF0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE0LE_1LF1LB_0RF0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RA_0RF0RG_1RD1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LA_0LF0LG_1LD1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LE_1LE1RC_1LF0LG_1LA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RE_1RE1LC_1RF0RG_1RA0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2775_15 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RA1LD_1LE1LC_1LA0RD_1RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LA1RD_1RE1RC_1RA0LD_1LG1LB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA0LD_0LE---_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RA0RD_0RE---_0LF0RB_1RB1LG_1RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_17 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0LB1RE_1RG0RF_1RA0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0RB1LE_1LG0LF_1LA0LB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_18 : ~halts (TM_from_str "1RB0LC_1LC1LE_1RF1RD_---1RE_0LB1LB_0RG0RA_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1LF1LD_---1LE_0RB1RB_0LG0LA_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_19 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE1LG_1RA0RF_1RC1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE1RG_1LA0LF_1LC1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2775_20 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_0RB1RE_0LB1RF_1RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_0LB1LE_0RB1LF_1LG0LC_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_21 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA1LD_1LE0LA_1LB0LF_0RG1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LA1RD_1RE0RA_1RB0RF_0LG1LB_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2775_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RB1LD_1RE1LA_1RC1RF_0RG0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LB1RD_1LE1RA_1LC1LF_0LG0LD_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_23 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD1RG_---1LB_1RF1LE_1RD0RA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD1LG_---1RB_1LF1RE_1LD0LA_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2775_24 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA1LD_0LB1RE_0LG1RF_0RA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA1RD_0RB1LE_0RG1LF_0LA1RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
