(* CTL7D_3103.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3103) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3103_00 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_0RB1LF_0LD0RE_1RC0LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LF_0LB1RF_0RD0LE_1LC0RG_1RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_01 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LG_1RE0LC_1RF0RD_0LD0RA_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RG_1LE0RC_1LF0LD_0RD0LA_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_02 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_1LE1LE_0LF0LD_1RA0LE_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LG_1RE1RE_0RF0RD_1LA0RE_0LF1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_1LE1LC_1LA1LF_0LD0RB_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LF_1RE1RC_1RA1RF_0RD0LB_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0LD_1RF0LE_1LD0LD_1RG0RD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0RD_1LF0RE_1RD0RD_1LG0LD_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_05 : ~halts (TM_from_str "1RB---_1LC0LC_0RF0LD_1RE0LC_1RF0RA_0LE0RG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LF0RD_1LE0RC_1LF0LA_0RE0LG_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_06 : ~halts (TM_from_str "1RB---_1LC0LD_1LE1LD_0LB0LA_1RE0RF_1RG0RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RE1RD_0RB0RA_1LE0LF_1LG0LC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_07 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LB_1RA0LD_0LG0LF_1RD0LB_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD1RB_1LA0RD_0RG0RF_1LD0RB_1LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_08 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1RC_1RE0LE_1RF0LC_1RG0RA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD1LC_1LE0RE_1LF0RC_1LG0LA_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_09 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1RC_1LE0RF_1RB0LB_1RG0RA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD1LC_1RE0LF_1LB0RB_1LG0LA_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LE0RC_0RF0RD_1RG1RA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LD0RB_0RE0LC_0LF0LD_1LG1LA_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0RG1RE_0RC1LF_0LC0LF_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0LG1LE_0LC1RF_0RC0RF_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1LB1LA_0RE1LF_0LG0RA_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_1RB1RA_0LE1RF_0RG0LA_1LG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_0LE1LA_1LB0LD_0RA0RG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_0RE1RA_1RB0RD_0LA0LG_0LC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB0LF_0RB1LD_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_1LB0RF_0LB1RD_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_15 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1LD_0RB1RB_1LC1RD_1LG0LC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF1RD_0LB1LB_1RC1LD_1RG0RC_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_16 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_0LE0LC_0LC1RA_0LD1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LA1RD_0RE0RC_0RC1LA_0RD1LG_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1LE0RC_0RG1LA_0LG1RB_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1RE0LC_0LG1RA_0RG1LB_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1RE0RC_0LC1RG_1LE0RE_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RB_1LE0LC_0RC1LG_1RE0LE_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_19 : ~halts (TM_from_str "1RB---_1LC1LB_1RE0LD_0RB0LG_1LA0RF_1LD1RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE0RD_0LB0RG_1RA0LF_1RD1LG_0LE0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_20 : ~halts (TM_from_str "1RB---_1LC1LD_1LE1RB_0LB1LB_0RF1RG_1RA1RE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_1RE1LB_0RB1RB_0LF1LG_1LA1LE_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3103_21 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LB_1RA0LA_1LB0RF_1RE1RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RB_1LA0RA_1RB0LF_1LE1LG_1LF0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_22 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LB1LD_0RG0RF_0RC0LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE0RD_1RB1RD_0LG0LF_0LC0RF_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_23 : ~halts (TM_from_str "1RB---_1LC1RC_0LG1LD_1RE0LD_0RG0RF_0LD1RA_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG1RD_1LE0RD_0LG0LF_0RD1LA_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3103_24 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RC1LE_1RF1LD_1RA0RG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LC1RE_1LF1RD_1LA0LG_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
