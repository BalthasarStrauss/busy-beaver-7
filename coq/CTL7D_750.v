(* CTL7D_750.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 750) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_00 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1RA_1LE0LD_0LF1LE_0RG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1LA_1RE0RD_0RF1RE_0LG1RB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_01 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1RG_1RA0LE_0LD0LC_0RE---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1LG_1LA0RE_0RD0RC_0LE---_0LB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LB0RF_1RE0LB_---0LC_1LG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_0RB0LF_1LE0RB_---0RC_1RG1LF_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_03 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD1LD_1LE1LB_1RA0LC_0RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_0RD1RD_1RE1RB_1LA0RC_0LG1LA_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_04 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD1RE_1LA1LB_---0RF_1RG0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_0RD1LE_1RA1RB_---0LF_1LG0RD_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_05 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RC_1RE0LB_0LC0RA_---1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LC_1LE0RB_0RC0LA_---1LG_0LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RC_1RE0LB_1RB0RA_---1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LC_1LE0RB_1LB0LA_---1LG_0LC1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_07 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD1RG_---1LE_0RC0LF_1LA1LG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD1LG_---1RE_0LC0RF_1RA1RG_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_08 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RD_1RG1LB_1RF1LC_---0RC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1LD_1LG1RB_1LF1RC_---0LC_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_09 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RF_---0LE_1RD1LB_1RG1RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1LF_---0RE_1LD1RB_1LG1LC_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_10 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RG_---1LE_1RC1LF_1LE0LB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1LG_---1RE_1LC1RF_1RE0RB_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_750_11 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD---_1LE0RA_1LF1LD_0LB0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD---_1RE0LA_1RF1RD_0RB0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_750_12 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD0RA_1LA0LA_0LB1LB_1LD0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD0LA_1RA0RA_0RB1RB_1RD0LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_750_13 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD0RA_1LA0LA_0LB1LB_1LD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD0LA_1RA0RA_0RB1RB_1RD0LG_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_14 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD0RG_1LA0RG_0LG1LA_---1RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD0LG_1RA0LG_0RG1RA_---1LG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_15 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD1RG_1RE0LC_1RF0LB_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD1LG_1LE0RC_1LF0RB_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_16 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD0RA_1RA1LE_---0LF_1LG1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD0LA_1LA1RE_---0RF_1RG1RD_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_750_17 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD0RG_0LB0LE_1RA0LB_0RC---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD0LG_0RB0RE_1LA0RB_0LC---_1LE1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_18 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB1RF_0RG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB1LF_0LG1RB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_19 : ~halts (TM_from_str "1RB0RF_1RC1LF_0RD1LB_1LE1RA_0LB---_0LC1RG_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_0LD1RB_1RE1LA_0RB---_0RC1LG_1LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_20 : ~halts (TM_from_str "1RB0RF_1RC1LF_0RD1RE_1LB1RB_1RD0RA_0LC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_0LD1LE_1RB1LB_1LD0LA_0RC0LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_21 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD0RG_1LF0LE_1RF0LB_1RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD0LG_1RF0RE_1LF0RB_1LA0RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_22 : ~halts (TM_from_str "1RB0RF_1RC1LF_1RD---_0RE0RD_1LA0LA_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1LD---_0LE0LD_1RA0RA_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_750_23 : ~halts (TM_from_str "1RB0RF_1RC1LG_0RD---_1LE0LB_1RA0LG_0LG0RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_0LD---_1RE0RB_1LA0RG_0RG0LE_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_750_24 : ~halts (TM_from_str "1RB0RF_1RC1LG_1RD0LE_1LE1RA_1RD1LF_0RG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1LD0RE_1RE1LA_1LD1RF_0LG1RC_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
