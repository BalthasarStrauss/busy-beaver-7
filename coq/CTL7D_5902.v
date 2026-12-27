(* CTL7D_5902.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5902) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_00 : ~halts (TM_from_str "1RB1RA_1LC1RF_---1LD_1LE0LG_0RF0RC_1RE0RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---1RD_1RE0RG_0LF0LC_1LE0LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5902_01 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RB1LD_1RA0LE_---0LF_0LD1LC_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0LB1RD_1LA0RE_---0RF_0RD1RC_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_02 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RC_0RA1LE_0RG1LF_1RA0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LC_0LA1RE_0LG1RF_1LA0RG_0LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_03 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD0RE_1LF1LE_1RG0LD_0RC1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD0LE_1RF1RE_1LG0RD_0LC1RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_04 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1LA0LE_1LC0LD_---1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LF_1RA0RE_1RC0RD_---1LG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_05 : ~halts (TM_from_str "1RB1RB_1LC0LC_0RD1LB_0RE1RD_1LD1RF_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_0LD1RB_0LE1LD_1RD1LF_1LA0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_06 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RE0LD_1LB1LF_0RA1RB_---0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_0LE0RD_1RB1RF_0LA1LB_---0RG_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_07 : ~halts (TM_from_str "1RB1RB_1LC1RG_0RF1LD_1LE0LC_0LC0LB_1RA---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_0LF1RD_1RE0RC_0RC0RB_1LA---_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_08 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0LD0LE_0RE1LB_0LA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0RD0RE_0LE1RB_0RA0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_09 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0RB0LE_0RD1LB_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0LB0RE_0LD1RB_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5902_10 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD0RD_0LF0LE_0RB0RC_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD0LD_0RF0RE_0LB0LC_1LA0RG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5902_11 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RD1LB_1RE0RB_---0RA_0RG1LC_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_1LD1RB_1LE0LB_---0LA_0LG1RC_1RF1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_12 : ~halts (TM_from_str "1RB1RC_0RC1LF_1RD---_0LE0RG_0RB1LE_0LD0LC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1LD---_0RE0LG_0LB1RE_0RD0RC_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_13 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD1RB_0LB0LF_1RA1LF_0RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD1LB_0RB0RF_1LA1RF_0LA0RG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_1RA1LB_0LE1LD_0RF1RC_0RG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1LA1RB_0RE1RD_0LF1LC_0LG1LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_15 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LG1LD_1LE0LF_0RB0LB_0RG---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RG1RD_1RE0RF_0LB0RB_0LG---_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_16 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0RA_0RG1RE_1RG1LF_0LF0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0LA_0LG1LE_1LG1RF_0RF0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_17 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_0LD1RA_1RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_0RD1LA_1LG1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_18 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_---0LE_1LF1LC_0RG0LD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_---0RE_1RF1RC_0LG0RD_0RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_19 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LB1RF_---1LE_1LF0RF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RB1LF_---1RE_1RF0LF_1RG0LA_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_20 : ~halts (TM_from_str "1RB1RC_1RC0RD_1RD1LF_1LE1RA_0RC0LE_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1LD1RF_1RE1LA_0LC0RE_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_21 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RA_1LB1LE_0RA0LD_1LC0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LA_1RB1RE_0LA0RD_1RC0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_22 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RC_1LF0LE_0RF1LE_0LD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LC_1RF0RE_0LF1RE_0RD1LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5902_23 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RE1LD_1RA0LE_1LG0LF_0LD0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LE1RD_1LA0RE_1RG0RF_0RD0RC_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5902_24 : ~halts (TM_from_str "1RB1RD_0RC1LB_1RD0LB_0RE1RC_1LE0LF_0LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1LD0RB_0LE1LC_1RE0RF_0RG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
