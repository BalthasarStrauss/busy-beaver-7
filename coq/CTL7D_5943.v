(* CTL7D_5943.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5943) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD0RE_0LE0LA_0RF0LF_1LF0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD0LE_0RE0RA_0LF0RF_1RF0LG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_01 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LD0RA_---1LE_1LG0RF_1LC1RE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RD0LA_---1RE_1RG0LF_1RC1LE_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5943_02 : ~halts (TM_from_str "1RB1RA_1RC1LE_0LD0RA_---0LE_1LG1LF_1LG0LB_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_0RD0LA_---0RE_1RG1RF_1RG0RB_0LC0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_03 : ~halts (TM_from_str "1RB1RA_1RC1RC_1LD0LE_---1LE_1RG1LF_0RA0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LC_1RD0RE_---1RE_1LG1RF_0LA0RG_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_04 : ~halts (TM_from_str "1RB1RB_0RC0RD_1RD---_1LE0RG_1LG1LF_0LF1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_1LD---_1RE0LG_1RG1RF_0RF1LA_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_05 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD0LB_1LE0RE_1RF0RD_1LB1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD0RB_1RE0LE_1LF0LD_1RB1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_06 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RE1LD_0RA0LF_0LA1RE_---1LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1LE1RD_0LA0RF_0RA1LE_---1RG_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_07 : ~halts (TM_from_str "1RB1RC_0RC0LB_0LD1LF_0RE1RG_1RF---_1LA0RD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_0RD1RF_0LE1LG_1LF---_1RA0LD_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_08 : ~halts (TM_from_str "1RB1RC_1LA1LC_1LC0RD_0RE0RF_0RB---_1LG0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RC_1RC0LD_0LE0LF_0LB---_1RG0LC_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_09 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RE0RB_0LF0RE_1LB0RC_1LG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_1LE0LB_0RF0LE_1RB0LC_1RG---_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_10 : ~halts (TM_from_str "1RB1RC_1LC---_1RA0LD_0RC1LE_0LB1LF_0LG1LC_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LA0RD_0LC1RE_0RB1RF_0RG1RC_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF1LD_1LE0LD_0RB0LB_1LG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF1RD_1RE0RD_0LB0RB_1RG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1LF0LG_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1RF0RG_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_13 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1RF0LG_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1LF0RG_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5943_14 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RF1RD_0LF1LE_1RF0LD_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LF1LD_0RF1RE_1LF0RD_1LG0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_15 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_0LF0LD_1LB0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_0RF0RD_1RB0RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_16 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RA0RD_1LG1LE_0LF1LD_0RA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LA0LD_1RG1RE_0RF1RD_0LA1RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_17 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LE1RD_1LB0RD_0LB0LF_0RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1RE1LD_1RB0LD_0RB0RF_0LA0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5943_18 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0LC_1LA0RE_1RA0RF_1RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0RC_1RA0LE_1LA0LF_1LG---_0LC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_19 : ~halts (TM_from_str "1RB1RD_0LC1LF_0RA0RD_1RE---_0LB0RG_1LE0LE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_0LA0LD_1LE---_0RB0LG_1RE0RE_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_20 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RC_0LE1LF_---0RB_0LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LC_0RE1RF_---0LB_0RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_21 : ~halts (TM_from_str "1RB1RD_1LB1RC_1LD0RB_1RA0LE_1LF1LG_---1LC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1LC_1RD0LB_1LA0RE_1RF1RG_---1RC_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_22 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE1LF_1LF0RG_1LE0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE1RF_1RF0LG_1RE0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_23 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_1RG0RF_1LE0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_1LG0LF_1RE0LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5943_24 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE1RF_1LD0RF_0RB0RG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE1LF_1RD0LF_0LB0LG_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
