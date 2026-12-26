(* CTL7D_2161.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2161) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_00 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1LC_1RE0RC_1LF1RG_1LB0LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1LD1RC_1LE0LC_1RF1LG_1RB0RF_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_01 : ~halts (TM_from_str "1RB---_1LC0LC_0LG1RD_1LG0RE_1RF0RC_0LC0RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RG1LD_1RG0LE_1LF0LC_0RC0LD_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_02 : ~halts (TM_from_str "1RB---_1LC0LD_0LD0LB_0LE0LC_0LF0LF_1RF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RD0RB_0RE0RC_0RF0RF_1LF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_03 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LA_1RF1LB_1LD0LG_1RE0RC_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RE1RA_1LF1RB_1RD0RG_1LE0LC_0LF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0RD_1RE0RB_0LF0RA_1LB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LC0LD_1LE0LB_0RF0LA_1RB0LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_05 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LC_1RE0LG_1RF0RD_1RA1RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RC_1LE0RG_1LF0LD_1LA1LG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_06 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC0LC_1RF0LC_1RG0RE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RE0RD_1RC0RC_1LF0RC_1LG0LE_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LC1LD_0LE1LD_1RF0LG_0RB0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RC1RD_0RE1RD_1LF0RG_0LB0LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_08 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_0LC1LG_1LG0RF_1RC0RG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LA1RD_0RC1RG_1RG0LF_1LC0LG_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_1RA1LC_0LF0RG_1RA0RB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_1LA1RC_0RF0LG_1LA0LB_1LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LG0LD_1LE0LB_1RF0RG_0LE0RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG0RD_1RE0RB_1LF0LG_0RE0LA_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_0LE1LG_0RC1RG_1RB0RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_0RE1RG_0LC1LG_1LB0LA_0RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LE_0LA0LC_1RG0RB_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LF0RD_1LA1RE_0RA0RC_1LG0LB_1RG0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RG_1RF0LC_0RA1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LG_1LF0RC_0LA1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LB_0LE0RG_1RF0LC_0RA1RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RB_0RE0LG_1LF0RC_0LA1LG_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2161_15 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_1LE0LB_0LF0LG_0RA1RB_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_1RE0RB_0RF0RG_0LA1LB_0RD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_16 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LB_0LF0LG_0RA1RB_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RB_0RF0RG_0LA1LB_0RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_1LE0LE_1LF0LC_1RG1RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA0RD_1RE0RE_1RF0RC_1LG1LC_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_0RE0RC_1RA0LE_1LG0RG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_0LE0LC_1LA0RE_1RG0LG_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_19 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0RE1RD_1LF0RB_0LG0RA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_0LE1LD_1RF0LB_0RG0LA_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_20 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_1RE0LC_1RB1RA_0RG1RD_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RD_1LE0RC_1LB1LA_0LG1LD_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_21 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LD_1RE0LC_1RA1LF_1RG0RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD1RD_1LE0RC_1LA1RF_1LG0LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_22 : ~halts (TM_from_str "1RB---_1LC0RF_1RF1LD_1LE0LD_0LC1LA_1LB0RG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LF1RD_1RE0RD_0RC1RA_1RB0LG_0RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_23 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LC_1RB1RA_1RG1RD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1LE0RC_1LB1LA_1LG1LD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2161_24 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0RE0LG_1LG1RF_1RD0RA_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD0RC_0LE0RG_1RG1LF_1LD0LA_0RB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
