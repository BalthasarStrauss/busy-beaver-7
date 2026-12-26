(* CTL7D_1739.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1739) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_00 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0LF_1RG1RA_0LB---_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0RF_1LG1LA_0RB---_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_01 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD---_1LE1RA_1LE0LF_0RA0LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1LD---_1RE1LA_1RE0RF_0LA0RG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1739_02 : ~halts (TM_from_str "1RB1RE_1RC1LG_0LD0LD_1LE1LC_0RA1RF_---1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_0RD0RD_1RE1RC_0LA1LF_---1LA_0RC1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_03 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0LA_1RA1LE_1RF0LB_---0RD_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0RA_1LA1RE_1LF0RB_---0LD_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_04 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0LF_1RA1LE_1RF0LB_---0RD_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0RF_1LA1RE_1LF0RB_---0LD_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_05 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0RD_1RA1LE_0RF0LB_---1LB_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0LD_1LA1RE_0LF0RB_---1RB_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_06 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0RD_1RA1LE_1RF0LB_---0RD_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0LD_1LA1RE_1LF0RB_---0LD_1RB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1739_07 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD0RE_1LF1LC_1RF0LC_0RA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD0LE_1RF1RC_1LF0RC_0LA0LB_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1739_08 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD1LC_0LE0LD_0LF1RA_1RF0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD1RC_0RE0RD_0RF1LA_1LF0LB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_09 : ~halts (TM_from_str "1RB1RE_1RC1RA_0LD0LG_0RA1LD_0RC0LF_---1LC_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_0RD0RG_0LA1RD_0LC0RF_---1RC_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_10 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0LG_1RC1LE_0RF0LD_1RB1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0RG_1LC1RE_0LF0RD_1LB1RC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_11 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RB_0LF0LE_1LC0LE_1LB0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LB_0RF0RE_1RC0RE_1RB0RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_12 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RB_0LF0LE_1LC0LE_1LB0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0LB_0RF0RE_1RC0RE_1RB0RG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_13 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD1LF_1RE0RE_1LE0LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1LD1RF_1LE0LE_1RE0RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_14 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0LD_1RE1LC_0RB1RF_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0RD_1LE1RC_0LB1LF_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_15 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0LD_1RE1LC_0RB1RF_---0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0RD_1LE1RC_0LB1LF_---0LG_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_16 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0LG_---0RA_0LF1LD_1LG1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0RG_---0LA_0RF1RD_1RG1RF_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_17 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RA_0LF0LE_0RG0LD_1LB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0LA_0RF0RE_0LG0RD_1RB1LA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_18 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RA_0LF0LE_0RG0LD_1LB1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0LA_0RF0RE_0LG0RD_1RB1LF_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_19 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD1RF_1LB1LE_1LF0LA_0LG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD1LF_1RB1RE_1RF0RA_0RG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_20 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_21 : ~halts (TM_from_str "1RB1RE_1RC1RB_1RD0LF_1LE0RG_0RA0RF_0LD1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1LD0RF_1RE0LG_0LA0LF_0RD1RF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_22 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1LB0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1RB0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1739_23 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD---_1LE1RG_1LB0LF_1LA1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD---_1RE1LG_1RB0RF_1RA1RF_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1739_24 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD1LA_1LE1RA_1RG0LF_1RE0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD1RA_1RE1LA_1LG0RF_1LE0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
