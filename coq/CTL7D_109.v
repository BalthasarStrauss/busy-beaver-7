(* CTL7D_109.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 109) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0LD_1LA1LG_1RA---_0LC0LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE0RD_1RA1RG_1LA---_0RC0RE_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0LD_1LA1LG_1RA---_1RA0LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE0RD_1RA1RG_1LA---_1LA0RE_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0LD_1LA1LG_1RA---_1RD0LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE0RD_1RA1RG_1LA---_1LD0RE_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RF0LD_1LA1LG_1RA---_1RA0LE_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LF0RD_1RA1RG_1LA---_1LA0RE_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RD0LD_1RA0LC_1LF0LA_1RC0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LD0RD_1LA0RC_1RF0RA_1LC0LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE1LD_0LC0LA_0RA0LE_1RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE1RD_0RC0RA_0LA0RE_1LG---_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LE_1RA0LE_1LC0LC_0RG0RD_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RE_1LA0RE_1RC0RC_0LG0LD_0LE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_07 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_1RE0LE_0LA0LD_1RG1RF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LA_1LE0RE_0RA0RD_1LG1LF_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_08 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_09 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RG_1LE1LD_0RF0RG_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1LG_1RE1RD_0LF0LG_0LA1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_10 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD---_1LE0LB_0RG1LF_0RB1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1LD---_1RE0RB_0LG1RF_0LB1RE_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_11 : ~halts (TM_from_str "1RB0RF_1RC0LB_1RD---_1LE0LB_0RG1LF_0RD1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1LD---_1RE0RB_0LG1RF_0LD1RE_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RF_1LE1LB_0LA0LG_1LE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0RD0LF_1RE1RB_0RA0RG_1RE1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_13 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LE_1LB1RF_1LF0LB_1RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD1RE_1RB1LF_1RF0RB_1LA0LG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_14 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RG_1LE---_0LG1LF_1LB0LF_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LG_1RE---_0RG1RF_1RB0RF_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_15 : ~halts (TM_from_str "1RB0RF_1RC0LF_0LD---_1LG1LE_0LG1LF_1RG0RD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0RD---_1RG1RE_0RG1RF_1LG0LD_1LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_16 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD0RA_1RE1LG_0LB0LD_1LB1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD0LA_1LE1RG_0RB0RD_1RB1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_17 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RA_1LE0RG_0LB1LB_1LB1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LA_1RE0LG_0RB1RB_1RB1RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_18 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD---_0LE0RF_0LB1LE_1RA0RE_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD---_0RE0LF_0RB1RE_1LA0LE_1RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_19 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD1RE_1LE0RC_1LF1LA_0LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD1LE_1RE0LC_1RF1RA_0RB0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_20 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1RC_1LF0LE_1LC1LE_0RA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1LC_1RF0RE_1RC1RE_0LA1RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_21 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1RG_1LE1LD_1RB1LF_1RD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD1LG_1RE1RD_1LB1RF_1LD0RD_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_22 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_1RB0LE_1RG1LC_0LC---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_1LB0RE_1LG1RC_0RC---_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_109_23 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LE_1RB0LC_1LC1LG_1RB---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RE_1LB0RC_1RC1RG_1LB---_1LD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_109_24 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RD_0LB1LE_0LA1LE_0RG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LD_0RB1RE_0RA1RE_0LG0LB_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
