(* CTL7D_5195.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5195) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG1RE_0LA1LF_0LA0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG1LE_0RA1RF_0RA0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_01 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0RE0LE_1RD1LF_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0LE0RE_1LD1RF_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1RF0LE_1RD0RF_0LC1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1LF0RE_1LD0LF_0RC1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_03 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1RF0LE_1RD1LD_---1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1LF0RE_1LD1RD_---1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_04 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0LA0LE_0LA0RF_0LG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0RA0RE_0RA0LF_0RG---_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RF_0LA0LE_0LA1LD_1LF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LF_0RA0RE_0RA1RD_1RF0LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_06 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1LE0LE_0LA0LF_0RD1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1RE0RE_0RA0RF_0LD1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_07 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0RA_1LB1LE_---1LF_1LG0LD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0LA_1RB1RE_---1RF_1RG0RD_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_08 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RD1RC_1LB1RE_0RE1RF_0RG---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LD1LC_1RB1LE_0LE1LF_0LG---_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LE0LD_1RE1RG_0RF0RA_1LC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1RE0RD_1LE1LG_0LF0LA_1RC1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LA1LE_1LF1LE_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RA1RE_1RF1RE_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_11 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LD1RE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RD1LE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_12 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LE0LA_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RE0RA_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_13 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LE1RE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RE1LE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_14 : ~halts (TM_from_str "1RB0LB_1LC---_1LD1LC_1RE0RA_0LD0RF_0LG1RF_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1RD1RC_1LE0LA_0RD0LF_0RG1LF_0RE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_15 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LF_1RD0RA_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RF_1LD0LA_0RE0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5195_16 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF1LD_0RE0RF_1RA0LC_1RD1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF1RD_0LE0LF_1LA0RC_1LD1RG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_17 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LA1RD_0LE1RE_1LF1RG_0LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0RA1LD_0RE1LE_1RF1LG_0RA0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RF0LD_0RA1LD_1RA0RE_0LC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LF0RD_0LA1RD_1LA0LE_0RC1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_19 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RG_1LE0RB_0RD1LF_---0LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LG_1RE0LB_0LD1RF_---0RA_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5195_20 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RA_1LE0RF_1LB0LE_1RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LA_1RE0LF_1RB0RE_1LG---_0LA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_21 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0LA_0LE1RG_1LF0RG_1LC1LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0LD0RA_0RE1LG_1RF0LG_1RC1RG_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_22 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RE_1LE---_1LA0RF_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LE_1RE---_1RA0LF_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_23 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LE_1RA0RF_0LA1LA_1RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_1LD1RE_1LA0LF_0RA1RA_1LB1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5195_24 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RE1LG_1LF1RF_1LF1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1RB_0LE1RG_1RF1LF_1RF1LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
