(* CTL7D_3212.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3212) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RB0LC_0LC0RD_1RG0RF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LB0RC_0RC0LD_1LG0LF_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3212_01 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RE_1RE0LD_0LF0RG_1LE1LD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0LE_1LE0RD_0RF0LG_1RE1RD_1RB1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3212_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RE0LD_0RF0LG_0LC1RD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LE0RD_0LF0RG_0RC1LD_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_03 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE1LB_1LF0RA_1LC0LC_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE1RB_1RF0LA_1RC0RC_0LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_04 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD0RB_0LE---_1LF0RC_1LA0RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD0LB_0RE---_1RF0LC_1RA0LA_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0LF_0LE1RF_1LF0LC_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0RF_0RE1LF_1RF0RC_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_06 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3212_07 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LC1RD_1RE1LA_0RF0LC_1RA0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RC1LD_1LE1RA_0LF0RC_1LA0LE_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_08 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0RA_1LE1RG_1LF1LD_1LA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0LA_1RE1LG_1RF1RD_1RA1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3212_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RF0RE_1RA0RC_1RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RC1RA_1LF0LE_1LA0LC_1LA0RG_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD0RA_1LE0RF_1LA0LD_0LB1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD0LA_1RE0LF_1RA0RD_0RB1LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_11 : ~halts (TM_from_str "1RB0LA_1LC---_0LE1RD_0RA1LE_1LG0RF_0LF1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0RE1LD_0LA1RE_1RG0LF_0RF1LG_1RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3212_12 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RA0RG_---0RG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LF_1LA0LG_---0LG_1RG1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_13 : ~halts (TM_from_str "1RB0LA_1LC1LA_---0LD_1RD0RE_1LF1RG_0LB0RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_---0RD_1LD0LE_1RF1LG_0RB0LA_1RG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_14 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD1LB_1LE0LC_1RC---_1RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD1RB_1RE0RC_1LC---_1LG0LB_1LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_15 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_1RG0LC_1LF0RF_0LD1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LE_1LG0RC_1RF0LF_0RD1RF_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_16 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LF0LE_1RD1LD_1RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RF0RE_1LD1RD_1LB0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3212_17 : ~halts (TM_from_str "1RB0LA_1RC1LE_1LD0RG_---0LE_1RB1LF_1LB1LC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1RD0LG_---0RE_1LB1RF_1RB1RC_0RC0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_18 : ~halts (TM_from_str "1RB0LA_1RC1LG_1RD---_1LE0RF_0LF1LE_1RA0LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1LD---_1RE0LF_0RF1RE_1LA0RG_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_19 : ~halts (TM_from_str "1RB0LB_0LC0RD_---1LA_1RE1LG_1RF1RB_1LD1LF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_---1RA_1LE1RG_1LF1LB_1RD1RF_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_20 : ~halts (TM_from_str "1RB0LB_0LC0RG_---1RD_0LE0RE_0RA1LF_1LD1LA_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_---1LD_0RE0LE_0LA1RF_1RD1RA_0RD1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_21 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1RE---_1RB1LF_0RA1LE_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1LE---_1LB1RF_0LA1RE_0LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_22 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD---_1LE1RF_1RF1RE_1LA0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD---_1RE1LF_1LF1LE_1RA0LG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_23 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RF_1LE0LE_0LA0LD_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD1LF_1RE0RE_0RA0RD_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3212_24 : ~halts (TM_from_str "1RB0LB_0RC1RF_0RD---_1RE1LD_1LF1RG_1LG0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_0LD---_1LE1RD_1RF1LG_1RG0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
