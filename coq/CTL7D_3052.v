(* CTL7D_3052.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3052) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_1RA0RF_0LA1RD_1LE0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_1LA0LF_0RA1LD_1RE0RG_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_01 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA0RG_1LA0LF_0LG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA0LG_1RA0RF_0RG0RB_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD---_1RD1RE_1RF0LG_1LA0RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD---_1LD1LE_1LF0RG_1RA0LA_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3052_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RB_0LA0RF_0LB1LG_0RD1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LB_0RA0LF_0RB1RG_0LD1LB_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_04 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1LC_1LB0LF_1LF0LG_---1RB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1RC_1RB0RF_1RF0RG_---1LB_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_05 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LB0LE_0LA0RF_---1RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RB0RE_0RA0LF_---1LG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LB1RD_1RE0RG_0LB0LE_1RF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RB1LD_1LE0LG_0RB0RE_1LF1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_1LA1RG_1RB1LD_0RA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_1RA1LG_1LB1RD_0LA0RA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_1LF0LG_1LD0LG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA---_1RF0RG_1RD0RG_0LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_0LD0LF_1LG0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_0RD0RF_1RG0RA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_10 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LC0LD_1RE1LD_0RF1LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RC0RD_1LE1RD_0LF1RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD---_1RD1RE_1RF0LG_1LA0RA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD---_1LD1LE_1LF0RG_1RA0LA_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0LC_1LE---_1LF1LF_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD0RC_1RE---_1RF1RF_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0LC1LF_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0RC1RF_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_14 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LD1LC_1RA1LA_1RF0RC_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RD1RC_1LA1RA_1LF0LC_1LG0RF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_15 : ~halts (TM_from_str "1RB1LE_1LC0RF_---1LD_1RC0LE_1LA1LG_1RE1RB_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---1RD_1LC0RE_1RA1RG_1LE1LB_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_16 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RE1LD_1LE---_1LB0LF_1LG0LA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LE1RD_1RE---_1RB0RF_1RG0RA_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_17 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_0LC1LE_0LF1LA_1LC1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LA0RD_0RC1RE_0RF1RA_1RC1LC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_18 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_0LG0LF_1LC0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_0RG0RF_1RC0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_19 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD1LC_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LD1RC_1RA0LC_1RF0RG_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_20 : ~halts (TM_from_str "1RB1LE_1RC0LA_1LD0RC_0RD0LA_1LF0LD_1LC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_1RD0LC_0LD0RA_1RF0RD_1RC0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_21 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD---_0LE1RF_0LB1LA_1RD0RG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD---_0RE1LF_0RB1RA_1LD0LG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3052_22 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0RB1RE_0RF1LA_0LA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LC_0LB1LE_0LF1RA_0RA0RG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3052_23 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1LG_1LA0LB_1LD1LB_1RC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1RG_1RA0RB_1RD1RB_1LC0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3052_24 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1RE0RB_1LA0LE_1LE1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LG_1LE0LB_1RA0RE_1RE1RC_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
