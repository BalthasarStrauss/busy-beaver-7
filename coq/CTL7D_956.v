(* CTL7D_956.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 956) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1LE_1LC0RG_0LF0LC_0RA0LF_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1RE_1RC0LG_0RF0RC_0LA0RF_1LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LE1LF_1LA0LF_1RG0LC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_1RE1RF_1RA0RF_1LG0RC_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LD_0RG0RF_1RB0RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RD_0LG0LF_1LB0LF_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LB_1LE0LE_0RF0LA_1LC0RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RB_1RE0RE_0LF0RA_1RC0LG_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1RD_1LD1LE_1RB1LB_1RA0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1LD_1RD1RE_1LB1RB_1LA0LG_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_1LE0LG_1LF0LB_0RG1RA_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LD_1RE0RG_1RF0RB_0LG1LA_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LG1LA_1LE0RD_0LF1LC_0RG0LE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1RG1RA_1RE0LD_0RF1RC_0LG0RE_1LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_07 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_0RE0LG_1RF0LF_1RA1RD_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD1RC_0LE0RG_1LF0RF_1LA1LD_0LE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_08 : ~halts (TM_from_str "1RB---_0LC1RG_1LE0LD_1RE0LB_1RF1LC_1RB0RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE0RD_1LE0RB_1LF1RC_1LB0LB_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_09 : ~halts (TM_from_str "1RB---_0RC---_0RD0LA_1RE1RB_1LF0LE_0RG0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_0LD0RA_1LE1LB_1RF0RE_0LG0RF_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_10 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_0RG0LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_0LG0RF_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_11 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1RF_0LE0LG_1RF1LE_1RG0LD_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1LF_0RE0RG_1LF1RE_1LG0RD_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_12 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_0LE1LD_0LG1LA_1LF1LE_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_0RE1RD_0RG1RA_1RF1RE_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_13 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE0LD_0LA1LD_1LA0LG_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE0RD_0RA1RD_1RA0RG_1RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_1LE1LD_1LA1RC_1RA1RG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LF_1RE1RD_1RA1LC_1LA1LG_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_15 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LA_1LE1LG_1RF0LD_0RC1RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RA_1RE1RG_1LF0RD_0LC1LA_0RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_16 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LG_0LE0RF_1RF1LA_1LC0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RG_0RE0LF_1LF1RA_1RC0LB_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_17 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RC_1LE0RG_1LF0LC_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LC_1RE0LG_1RF0RC_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_18 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1LA_1RE1RG_0LF0RD_1LB0LC_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD1RA_1LE1LG_0RF0LD_1RB0RC_0LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_19 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_20 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RC_0RE0LF_1LF0LF_0LG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LC_0LE0RF_1RF0RF_0RG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_21 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LG_1RE0LC_1RF0RD_1RC0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0RG_1LE0RC_1LF0LD_1LC0LA_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_956_22 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0LB_1LE1RA_1RF1LC_1RD0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_0RD0RB_1RE1LA_1LF1RC_1LD0LG_1LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_956_23 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LC_0LE1RD_1RF0LC_0RG0RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RC_0RE1LD_1LF0RC_0LG0LD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_956_24 : ~halts (TM_from_str "1RB---_1LC0LA_1RE0LD_1LB1RB_1RF0LF_0LC0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LE0RD_1RB1LB_1LF0RF_0RC0LG_1LF0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
