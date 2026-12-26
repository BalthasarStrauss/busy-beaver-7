(* CTL7D_1944.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1944) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1944_00 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RE0LD_0RB0LC_0LA0RF_1RA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LE0RD_0LB0RC_0RA0LF_1LA0LD_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_01 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LC_1RD0LB_1RF0LE_0LG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RC_1LD0RB_1LF0RE_0RG0LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_02 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_1RA1LG_0RF---_0LA1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_1LA1RG_0LF---_0RA1LF_1LD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_0LC0LF_1RA0RC_1RF1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_0RC0RF_1LA0LC_1LF1RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RA0LD_0LE1RD_1RA1LF_1LE0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LA0RD_0RE1LD_1LA1RF_1RE0LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_05 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LC_1LE0RB_0RF0LE_0LB---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1LD0RC_1RE0LB_0LF0RE_0RB---_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA---_0LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1LE1RF_1LB0LB_0RA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1RE1LF_1RB0RB_0LA0LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LA1LE_1RB0LF_1LE0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RA1RE_1LB0RF_1RE0RE_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LE1LE_1RB0LF_1RG0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RE1RE_1LB0RF_1LG0RE_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RD_1RA0LE_1LF0LD_0LC1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LD_1LA0RE_1RF0RD_0RC1LD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1944_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_0LD0LC_1RD1RE_1LF0RG_---1LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0RD0RC_1LD1LE_1RF0LG_---1RC_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1944_12 : ~halts (TM_from_str "1RB0RG_1RC0RG_0RD---_1LE0RA_1LF1LG_1RD0LF_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_0LD---_1RE0LA_1RF1RG_1LD0RF_0RE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_13 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1LB_1LC---_1RF0LC_1LE1RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD1RB_1RC---_1LF0RC_1RE1LA_1LF1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_15 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD1RD_1LE0LE_1LF1LD_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD1LD_1RE0RE_1RF1RD_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_16 : ~halts (TM_from_str "1RB1LA_0LA1LC_1LF1RD_0RC1LE_---0LF_1RG0LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1RC_1RF1LD_0LC1RE_---0RF_1LG0RD_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_17 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD0LB_1LE0RA_1LF0LD_1RD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB0LC_1LD0RB_1RE0LA_1RF0RD_1LD1RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_18 : ~halts (TM_from_str "1RB1LA_0LC1LD_1LA0RC_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1RA0LC_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_19 : ~halts (TM_from_str "1RB1LA_0RC0LE_0RD1RF_1LD1LE_0RA0LA_---1RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_0LD1LF_1RD1RE_0LA0RA_---1LG_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_20 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LE1RF_0LA1LE_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RE1LF_0RA1RE_1LG1LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_21 : ~halts (TM_from_str "1RB1LA_0RC0LF_0LD0RD_1LE1RF_1LE0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0RD0LD_1RE1LF_1RE0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_22 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LG_1LC1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RG_1RC1RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_23 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RE_1LD0LA_1LD1RF_0RG1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LE_1RD0RA_1RD1LF_0LG1LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1944_24 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_0LF1LD_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_0RF1RD_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
