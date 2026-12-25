(* CTL7D_537.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 537) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_00 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RG_0LE0LD_1RF0RB_1RE1LB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA1LG_0RE0RD_1LF0LB_1LE1RB_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_01 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RA_1LE0LF_1RD0LF_1RA0LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1LA_1RE0RF_1LD0RF_1LA0RG_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_02 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RG_1LE1RB_1LF1LE_1RB0LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LG_1RE1LB_1RF1RE_1LB0RF_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_03 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LF_1LD0LE_1LF1RA_0RG0LC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RF_1RD0RE_1RF1LA_0LG0RC_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_04 : ~halts (TM_from_str "1RB---_0RC1RF_0RD1RB_0LE1RB_1LA0LG_1LE1RC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD1LB_0RE1LB_1RA0RG_1RE1LC_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_05 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0LC_0LE0LD_0LF1LB_1RF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0RC_0RE0RD_0RF1RB_1LF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_1LE1LC_1LA1LF_0LD0RB_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LF_1RE1RC_1RA1RF_0RD0LB_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_07 : ~halts (TM_from_str "1RB---_1LC0LA_1RE1LD_1RE0LF_1LB0RC_1LG0LC_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LE1RD_1LE0RF_1RB0LC_1RG0RC_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_08 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1RD_1RF1LE_1LB0RD_1RG1RB_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RA1LD_1LF1RE_1RB0LD_1LG1LB_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_09 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_1LB0LG_0RA1RB_0LD1RC_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_1RB0RG_0LA1LB_0RD1LC_0RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_537_10 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1RB_0RF1LE_0LF0LA_1RB0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RD1LB_0LF1RE_0RF0RA_1LB0RG_0RD1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_0RG0RF_0RA1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_0LG0LF_0LA1LE_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RG1RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LG1LB_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE1RG_1RF0LC_0RA0LF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE1LG_1LF0RC_0LA0RF_1RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_537_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LG_1RF0RB_0LA1RE_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RG_1LF0LB_0RA1LE_1RB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1RB1RA_0RG1RD_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1LB1LA_0LG1LD_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1LC_0LF0LC_0RA1RB_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG1RD_1RE1RC_0RF0RC_0LA1LB_0RG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_17 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LC0LB_1RF0LE_1LB0RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RC0RB_1LF0RE_1RB0LA_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_18 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RB0LC_1RF0RF_0LF1RA_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0LB0RC_1LF0LF_0RF1LA_1LE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_19 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LB0LG_0RF1RE_1LB0RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_0RB0RG_0LF1LE_1RB0LE_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_20 : ~halts (TM_from_str "1RB---_1LC1LF_1RE1RD_1RF0RE_1LF0RA_0RC0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1LE1LD_1LF0LE_1RF0LA_0LC0RG_0RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_21 : ~halts (TM_from_str "1RB---_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RG1RC_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LG1LC_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_22 : ~halts (TM_from_str "1RB---_1LC1RC_0LD0LC_0RE1LE_1RF1LB_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RD0RC_0LE1RE_1LF1RB_0LG1LF_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_23 : ~halts (TM_from_str "1RB---_1LC1RC_1LE0RD_1RG0RB_1LF0LC_0LA1LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1RE0LD_1LG0LB_1RF0RC_0RA1RG_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_537_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0LD_1RE0LE_0RB0LG_0RG0RB_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RF0RD_1LE0RE_0LB0RG_0LG0LB_0RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
