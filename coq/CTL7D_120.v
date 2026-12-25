(* CTL7D_120.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 120) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_00 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF1LG_1LE0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF1RG_1RE0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_01 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF1RG_1LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF1LG_1RE0RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_02 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LE0LA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RE0RA_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_03 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LF0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RF0RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_04 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LF0LA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RF0RA_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_05 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LG0LA_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RG0RA_1RF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_06 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LG_1LF---_1LG0LA_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RG_1RF---_1RG0RA_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RE_0RE---_1LF0RA_0LF1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LE_0LE---_1RF0LA_0RF1RG_1LC0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_08 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_0RE1LE_0RF---_0LG0LF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_0LE1RE_0LF---_0RG0RF_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_09 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD1RA_1RE0LF_1LF---_0LG0RF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_0LD1LA_1LE0RF_1RF---_0RG0LF_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_10 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0LA_1RE0RC_1LF---_0LA0LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD0RA_1LE0LC_1RF---_0RA0RF_1LG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_11 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0LG_1LE0RE_1LF1RE_---0LA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD0RG_1RE0LE_1RF1LE_---0RA_0RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_12 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RA_0RE0LF_0LF---_1RG0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LA_0LE0RF_0RF---_1LG0RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_13 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RA_0RE0LF_1LF---_0LB0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LA_0LE0RF_1RF---_0RB0RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_14 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD1RA_1RE0LF_0RF---_1LE0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD1LA_1LE0RF_0LF---_1RE0RG_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_15 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LD0RD_0LA1LE_1RF0LA_---0RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1RD0LD_0RA1RE_1LF0RA_---0LG_0RA1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_120_16 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_0LC1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_0RC1RF_1LG0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_120_17 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_0LD1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_0RD1RF_1LG0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_120_18 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_1LC1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_1RC1RF_1LG0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_19 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0RE_0LA1RF_1LD1LF_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD0LE_0RA1LF_1RD1RF_1LG0RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_120_20 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RG_0LA1RF_---1LF_1RG0LA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1LG_0RA1LF_---1RF_1LG0RA_1LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_21 : ~halts (TM_from_str "1RB1LA_0RC1LF_1LD0RG_0LE1LC_1LA0LB_---0LA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1RD0LG_0RE1RC_1RA0RB_---0RA_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_22 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0LA_0RE0LC_1LF0LA_0LB---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0RA_0LE0RC_1RF0RA_0RB---_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_23 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD0LA_0RE0LE_1LF0LA_0LB---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD0RA_0LE0RE_1RF0RA_0RB---_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_120_24 : ~halts (TM_from_str "1RB1LA_0RC1LG_1RD1LD_0RE0LC_1LF0LA_0LB---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RG_1LD1RD_0LE0RC_1RF0RA_0RB---_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
