(* CTL7D_6546.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6546) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0LF_1LE0RA_1LF1RF_0LG0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD0RF_1RE0LA_1RF1LF_0RG0LE_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_01 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RE_1LC0RA_0LG0RF_1LE1RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LE_1RC0LA_0RG0LF_1RE1LE_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_0RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_03 : ~halts (TM_from_str "1RB---_0LC1RG_1LE1LD_0LC1LG_0RF0LD_1LD0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RE1RD_0RC1RG_0LF0RD_1RD0LA_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LC_0RE0RB_0RG0LF_1LE1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RC_0LE0LB_0LG0RF_1RE1RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6546_05 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RF_0LD1LE_0LA0LE_1RG0RC_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LF_0RD1RE_0RA0RE_1LG0LC_0LG1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RF1RD_1LE0LF_1RD0RD_1LG0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LF1LD_1RE0RF_1LD0LD_1RG0LA_1RE0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6546_07 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LC_0RE1RB_0RF1RE_1RG0RB_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RC_0LE1LB_0LF1LE_1LG0LB_0LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE0LG_1RC1LE_0LF1RC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_0RE0RG_1LC1RE_0RF1LC_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6546_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA1LG_0RF1LD_1RC0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RB_1RA1RG_0LF1RD_1LC0LA_0RC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_10 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RE_1LC0LG_1RG0LF_1LE0LF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LE_1RC0RG_1LG0RF_1RE0RF_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_11 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LF_0RG0RE_0LF1RA_1LG1LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RF_0LG0LE_0RF1LA_1RG1RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_1LF0RE_1RA0LD_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_1RF0LE_1LA0RD_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6546_13 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LD_1LE0LE_0LF1RA_1RA1LB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0RD_1RE0RE_0RF1LA_1LA1RB_1LE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1LG0RE_1RA0LF_1LG0LD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1RG0LE_1LA0RF_1RG0RD_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF1LE_---0RC_1LG0RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF1RE_---0LC_1RG0LA_1RB0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_16 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RF1LE_1LB0RC_1LG0RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LF1RE_1RB0LC_1RG0LA_0LD0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_17 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LF_1RE1LG_0RF0LD_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0LD0RF_1LE1RG_0LF0RD_1RG0LA_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6546_18 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD0RD_1LE1RB_1LG0LF_0LG---_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD0LD_1RE1LB_1RG0RF_0RG---_0LB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_19 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RF_1RA1LE_1LD0LC_1RG1LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0RD0LF_1LA1RE_1RD0RC_1LG1RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_20 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RA_1LE---_1LF0LF_1LA1LE_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LA_1RE---_1RF0RF_1RA1RE_1RC0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_21 : ~halts (TM_from_str "1RB0LB_0LC1RB_---0RD_1LE0RF_0LF0LA_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LB_---0LD_1RE0LF_0RF0RA_1RG0LD_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_22 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RG0RD_1RE1LC_1RF---_1RG0RA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_0LG0LD_1LE1RC_1LF---_1LG0LA_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_23 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LA0RD_1RE---_1RF---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RA0LD_1LE---_1LF---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6546_24 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1LC1RE_1RF---_0RG0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LA0LD_1RC1LE_1LF---_0LG0LA_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
