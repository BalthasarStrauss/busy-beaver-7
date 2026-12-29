(* CTL7D_6507.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6507) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RF_1LE0RA_1LF1RF_0LG0RE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LF_1RE0LA_1RF1LF_0RG0LE_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_01 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_1LB1RF_1RD0RC_0RG0RA_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1RE0RD_1RB1LF_1LD0LC_0LG0LA_1LC0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_02 : ~halts (TM_from_str "1RB---_0LC1LB_0LD1LB_1RE0RA_0RF0RD_0RG0RB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RD1RB_1LE0LA_0LF0LD_0LG0LB_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_03 : ~halts (TM_from_str "1RB---_0LC1LB_0LD1LB_1RE0RA_0RF0RD_1RG0RB_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RD1RB_1LE0LA_0LF0LD_1LG0LB_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1RG_0RF0LB_1LB0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1LG_0LF0RB_1RB0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RA_0RE0LG_1RF1RF_1RC0LF_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LA_0LE0RG_1LF1LF_1LC0RF_0RD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_06 : ~halts (TM_from_str "1RB---_0RC1RG_0LD1RB_1LE0RA_1LB0LF_1LB0RC_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD1LB_1RE0LA_1RB0RF_1RB0LC_0LD0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_07 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LD_0LE0RA_1RF1LE_1RB1RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RD_0RE0LA_1LF1RE_1LB1LG_1LF0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_0RF1LD_1RC0RA_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_0LF1RD_1LC0LA_0RC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_1LE0LB_1RF0RC_0RG0RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_1RE0RB_1LF0LC_0LG0LA_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_10 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RG_0RB1LD_0LF1LC_0RA1RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LG_0LB1RD_0RF1RC_0LA1LB_1LF1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_11 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RF_1RE0RG_1LB0LD_0LB1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0LF_1LE0LG_1RB0RD_0RB1LA_1LF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_12 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RE_1LB0LD_0LF1RG_0RA1LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LE_1RB0RD_0RF1LG_0LA1RD_0LB0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1LE_0RF0LE_1LD1LG_1LB1RA_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB1RE_0LF0RE_1RD1RG_1RB1LA_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_14 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LG_0RF0RE_1LD1RA_1RG0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RG_0LF0LE_1RD1LA_1LG0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_15 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_0RG0RC_1LF0LD_1RE0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_0LG0LC_1RF0RD_1LE0RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RA_1LE1RE_0LF0RD_0RG0LE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LA_1RE1LE_0RF0LD_0LG0RE_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_---1LC_1LB0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_---1RC_1RB0LA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_18 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_1LB1LC_1LB0RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_1RB1RC_1RB0LA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_19 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_0LD0RC_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_0RD0LC_0LG0RD_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_20 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD0LD_1LA1RE_0RB1RG_1LD0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD0RD_1RA1LE_0LB1LG_1RD0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_21 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1RA---_0RF1LA_0LF1RG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1LA---_0LF1RA_0RF1LG_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_22 : ~halts (TM_from_str "1RB0LA_1RC1LA_1LB0RD_---1RE_0RF1RB_1RG1LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1RB0LD_---1LE_0LF1LB_1LG1RF_1LA0LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6507_23 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RB0LD_1LC1RD_1RF1LA_0RG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LB0RD_1RC1LD_1LF1RA_0LG1LA_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6507_24 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RE0LD_1LC1RD_0RG1RA_1RE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LE0RD_1RC1LD_0LG1LA_1LE1RA_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
