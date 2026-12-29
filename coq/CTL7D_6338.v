(* CTL7D_6338.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6338) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6338_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LB_1LE1RG_0RG0LF_0LE0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RB_1RE1LG_0LG0RF_0RE0RD_0LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RF_1LE0RG_1LC0LA_0RB1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LF_1RE0LG_1RC0RA_0LB1LF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_02 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LB_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_03 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE0RF_0LE1RD_1LA0LE_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE0LF_0RE1LD_1RA0RE_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_04 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LE---_0LE1RA_1LF0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RE---_0RE1LA_1RF0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_0LE0LB_1RF0RA_1RG0RB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RB1LC_0RE0RB_1LF0LA_1LG0LB_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_06 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RC_1LB1RC_1LF0RC_0LG0LA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0LC_1RB1LC_1RF0LC_0RG0RA_0RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_07 : ~halts (TM_from_str "1RB---_0RC1RA_1LC1RD_1RE0RC_1LF1RF_0RG0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RC1LD_1LE0LC_1RF1LF_0LG0RF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6338_08 : ~halts (TM_from_str "1RB---_0RC1RE_1LC1LD_0LE0LF_0RA0LD_0LG1RE_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RC1RD_0RE0RF_0LA0RD_0RG1LE_0LG1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_09 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RG_1LE0RA_1LF0LD_1RE0LE_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LG_1RE0LA_1RF0RD_1LE0RE_0RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_10 : ~halts (TM_from_str "1RB---_1LB0LC_1RA0LD_1LA1RE_1RF0LB_1LC0RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LA0RD_1RA1LE_1LF0RB_1RC0LG_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_11 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_0LE0RD_0RF0LB_0LG0RC_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_0RE0LD_0LF0RB_0RG0LC_1RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_12 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_1RC0RF_0RD1RB_1RG1RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RE0RD_1LC0LF_0LD1LB_1LG1LA_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LG0LD_0LE1RF_1RA1LD_1RE1RC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RG0RD_0RE1LF_1LA1RD_1LE1LC_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_1RE1RG_1LF0RG_0LB1LA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0RD_1LE1LG_1RF0LG_0RB1RA_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_15 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE1LA_1RF0LB_1RG0RD_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_0RE1RA_1LF0RB_1LG0LD_1RG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_16 : ~halts (TM_from_str "1RB---_1LC1LE_0LC0LD_0RA1RF_1LG1RD_0RB0RF_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RC0RD_0LA1LF_1RG1LD_0LB0LF_1RE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_17 : ~halts (TM_from_str "1RB---_1LC1LF_0LC1RD_0RE0RD_0RB0LG_0LA1RB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RC1LD_0LE0LD_0LB0RG_0RA1LB_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_18 : ~halts (TM_from_str "1RB---_1LC1RE_0LB0LD_1RD1RA_1LF1RG_1LB0RF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RB0RD_1LD1LA_1RF1LG_1RB0LF_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_19 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA0RB_1RF1RA_0RD1RB_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RG0RD_1LA0LB_1LF1LA_0LD1LB_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_20 : ~halts (TM_from_str "1RB---_1RC---_1LC1LD_1LG1RE_0RF0RE_0RD0LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RC1RD_1RG1LE_0LF0LE_0LD0RC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_21 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_1LG0LE_1LA1RB_0RB0RF_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_1RG0RE_1RA1LB_0LB0LF_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6338_22 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RC_0LF1LB_0RE0RD_0RG1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LC_0RF1RB_0LE0LD_0LG1RG_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6338_23 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LE1RE_0RA1LB_1LB0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LB_0RE1LE_0LA1RB_1RB0RG_0RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6338_24 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LE1RE_0RA1LB_1RD0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LB_0RE1LE_0LA1RB_1LD0RG_0RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
