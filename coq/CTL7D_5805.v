(* CTL7D_5805.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5805) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0LD_0LE0RC_1LC0LD_0RG0RB_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LF0RD_0RE0LC_1RC0RD_0LG0LB_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_01 : ~halts (TM_from_str "1RB---_0LC0LG_0LF1RD_1RE0RD_1LF1LC_0LE1LB_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_0RF1LD_1LE0LD_1RF1RC_0RE1RB_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LA1LD_1LE0LB_0RF0RE_1LB1RF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RA1RD_1RE0RB_0LF0LE_1RB1LF_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_03 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0LD_0LC0RE_1RF0LD_0RG1RF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RE0RD_0RC0LE_1LF0RD_0LG1LF_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5805_04 : ~halts (TM_from_str "1RB---_0LC0RA_1RA1LD_0RE0LG_0RB0LF_1RC0RD_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LA_1LA1RD_0LE0RG_0LB0RF_1LC0LD_1RE0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_05 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LC_0RA1LE_0LB0LA_0RG1LB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RC_0LA1RE_0RB0RA_0LG1RB_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_06 : ~halts (TM_from_str "1RB---_0LC0RF_1RG1LD_0LE0LC_0RA0LG_1RC0LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LG1RD_0RE0RC_0LA0RG_1LC0RE_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_07 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RC0LG_0LE0LF_0LG1RA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RE1LD_0LC0RG_0RE0RF_0RG1LA_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5805_08 : ~halts (TM_from_str "1RB---_0LC1LG_1LD1RD_1LE0LD_0LF1RF_1RA1RC_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RG_1RD1LD_1RE0RD_0RF1LF_1LA1LC_0LE0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_09 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1LC_0RB0LF_1RG1LF_0RD0LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RD1RC_0LB0RF_1LG1RF_0LD0RC_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_10 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1RE_1LF1LE_0RG0RF_1RC0LD_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RA1LE_1RF1RE_0LG0LF_1LC0RD_1LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_11 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RC_1LE0RG_1LB0LE_1RC1LB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LC_1RE0LG_1RB0RE_1LC1RB_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_12 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_0RE0LD_1LF---_0LF1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_0LE0RD_1RF---_0RF1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_13 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0RC_0RE0LG_1LF0LA_1LB0LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD0LC_0LE0RG_1RF0RA_1RB0RD_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_14 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1RE1LD_1LC0LE_1RA0LG_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1LE1RD_1RC0RE_1LA0RG_0LG0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_15 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1LC0LF_0RB0LC_0LG0RB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1RC0RF_0LB0RC_0RG0LB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_16 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RG_0LD1RA_1LF0RB_1LE1LC_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LG_0RD1LA_1RF0LB_1RE1RC_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_17 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LE_1LE0RB_1LF0RG_0LG1RD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0RE_1RE0LB_1RF0LG_0RG1LD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_18 : ~halts (TM_from_str "1RB---_0RC0RF_1LB1RD_1LD1LE_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RB1LD_1RD1RE_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_19 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RD_1LE0LG_1LC0RF_0RE1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RB1LD_1RE0RG_1RC0LF_0LE1LF_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5805_20 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LG_1LE1RB_0RA1LF_0LE0LD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD0RG_1RE1LB_0LA1RF_0RE0RD_1RG0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5805_21 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RA_0LE1RB_1LF1RF_1LD0LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LA_0RE1LB_1RF1LF_1RD0RG_1LC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_22 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0RB_0RE0RG_1LF0LC_0LF1RA_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0LB_0LE0LG_1RF0RC_0RF1LA_1RG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_23 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_0LB1LE_1RF0LC_0RE1RB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_0RB1RE_1LF0RC_0LE1LB_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5805_24 : ~halts (TM_from_str "1RB---_1LC0RB_1RD1LB_1LE1RD_0LG1LF_1RB0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD1RB_1RE1LD_0RG1RF_1LB0RE_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
