(* CTL7D_3074.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3074) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3074_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LC_0RE1RE_1RA0LE_1LG1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RC_0LE1LE_1LA0RE_1RG1LD_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LD_1RB1LA_0RG1RF_0RC0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RD_1LB1RA_0LG1LF_0LC0LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3074_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1LA0RG_1LE1RD_---0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RC_1RA0LG_1RE1LD_---0RD_1LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA0LD_1LE0RB_1RC1LC_0LG1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA0RD_1RE0LB_1LC1RC_0RG1LD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_04 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD1RE_1LB---_1LA0RA_1RG1LF_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD1LE_1RB---_1RA0LA_1LG1RF_0RF0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LF0LE_0LG1LF_1LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RF0RE_0RG1RF_1RA0RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0RG_1LA1LE_0LA1LA_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE0LG_1RA1RE_0RA1RA_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1LE_0RF0LC_0LB0RE_0RA1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1RE_0LF0RC_0RB0LE_0LA1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_08 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LE_1RE1RD_1LF0RA_1RE0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RE_1LE1LD_1RF0LA_1LE0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RE_0RG1LE_0RC0LA_---1LG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LE_0LG1RE_0LC0RA_---1RG_1RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_10 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RA_---1LE_1LA0LB_1RG0RB_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1LA_---1RE_1RA0RB_1LG0LB_1RG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_---0RE_1LF1RB_1LA0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD---_---0LE_1RF1LB_1RA0RA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LF_1RE1RC_1LD0RA_0LB0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1RF_1LE1LC_1RD0LA_0RB0RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_1LF0LE_0LA1RD_0RA1LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_1RF0RE_0RA1LD_0LA1RD_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1RA_0LE0LD_1RE0RC_1LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1LA_0RE0RD_1LE0LC_1RD1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_15 : ~halts (TM_from_str "1RB0LG_0LB0RC_1LD0RE_1LE0LF_1LA1RC_1LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1RD0LE_1RE0RF_1RA1LC_1RG---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_16 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1LC_1RE0LA_0RG0RF_1RC0RD_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RD1RC_1LE0RA_0LG0LF_1LC0LD_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_17 : ~halts (TM_from_str "1RB0LG_0LC0LF_0RE1LD_1LC0LA_1LB1RE_1RD1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RF_0LE1RD_1RC0RA_1RB1LE_1LD1LC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_18 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RA1LD_1LE---_1RF1RE_1LG1RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LA1RD_1RE---_1LF1LE_1RG1LE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_19 : ~halts (TM_from_str "1RB0LG_0LC1LC_1LG1RD_1RE1RF_0LF---_1LF0RC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1RG1LD_1LE1LF_0RF---_1RF0LC_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_20 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1RG_1LE1RD_0LF0LE_0LG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1LG_1RE1LD_0RF0RE_0RG1RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_21 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD0RB_0RE1LA_1LF1RD_1LC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD0LB_0LE1RA_1RF1LD_1RC---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_22 : ~halts (TM_from_str "1RB0LG_1LB0RC_0RD0LD_1RE1LB_0RF---_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_0LD0RD_1LE1RB_0LF---_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_23 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RA_0RB1RE_---0RF_1LB1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD1LA_0LB1LE_---0LF_1RB1LC_0LA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3074_24 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LA1RD_0RC1LE_---0LF_1RD0LD_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RG_1RA1LD_0LC1RE_---0RF_1LD0RD_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
