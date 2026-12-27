(* CTL7D_4731.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4731) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RF0LD_1LA0RB_0RG0LB_1LE1LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LF0RD_1RA0LB_0LG0RB_1RE1RC_1LF1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_01 : ~halts (TM_from_str "1RB---_0LC0LE_1LB1RD_1LC0RD_1RF1RG_1LG0RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RB1LD_1RC0LD_1LF1LG_1RG0LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LC_0RE1RD_1LA1RF_1RB1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD1RC_0LE1LD_1RA1LF_1LB1LG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_03 : ~halts (TM_from_str "1RB---_0LC1LD_1LB0RD_1LE0RF_1RF0LA_1LC0RG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RB0LD_1RE0LF_1LF0RA_1RC0LG_1LF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_1LE0LE_0RB1LF_0LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_1RE0RE_0LB1RF_0RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1RE---_0LE1LB_0RF0RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1LE---_0RE1RB_0LF0LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_06 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LF0RF_0RG0LC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RF0LF_0LG0RC_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_07 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0RB_1LE1RC_1LA0LF_1LC1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD0LB_1RE1LC_1RA0RF_1RC1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LF1LD_0LE1LA_0LC1LB_1RG1LG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RF1RD_0RE1RA_0RC1RB_1LG1RG_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_09 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0LB_0RE0LC_1RF0RG_0LB1RA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0RD0RB_0LE0RC_1LF0LG_0RB1LA_1LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_10 : ~halts (TM_from_str "1RB---_1LC1RB_0RE1LD_0LC1LF_0RB0RG_1LB0RC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0LE1RD_0RC1RF_0LB0LG_1RB0LC_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RB_0RB1LE_0LF0LA_1LF1LG_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LB_0LB1RE_0RF0RA_1RF1RG_0LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_12 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RE_0RE0LB_1RF1RA_1LB0RC_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LE_0LE0RB_1LF1LA_1RB0LC_0RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_13 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RG_1LA0RE_1LF0RG_0LF0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LG_1RA0LE_1RF0LG_0RF0RC_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_14 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1RG_1LC0LE_1RE1RF_0RC1RA_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1LG_1RC0RE_1LE1LF_0LC1LA_1RD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_15 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LE1LD_1LB1LF_1LA1RG_1LA0RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RE1RD_1RB1RF_1RA1LG_1RA0LF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_16 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RE1LA_0LG1LC_1RF0LC_1RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_0LE1RA_0RG1RC_1LF0RC_1LA1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_17 : ~halts (TM_from_str "1RB0LC_0LC---_0LD1LD_1RE0LE_0RE1LF_1LG1RF_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC---_0RD1RD_1LE0RE_0LE1RF_1RG1LF_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_18 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RG_1LE0LD_1LF1LA_1RC0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD1LG_1RE0RD_1RF1RA_1LC0LG_1RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_19 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LC_1RE1RA_1LF1RG_1LD1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LB1RC_1LE1LA_1RF1LG_1RD1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4731_20 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0LG_1LE0RF_1RF0LE_1LC0RD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_0RD0RG_1RE0LF_1LF0RE_1RC0LD_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1LB1LF_0RD---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1RB1RF_0LD---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_22 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1LB1LF_1LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1RB1RF_1RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_23 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA1LF_1LB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA1RF_1RB---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4731_24 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1LE0LG_1RA1LF_1LE---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1RE0RG_1LA1RF_1RE---_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
