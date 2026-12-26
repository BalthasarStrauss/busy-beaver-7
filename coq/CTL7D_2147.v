(* CTL7D_2147.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2147) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RB0RE_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LB0LE_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RB0RE_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LB0LE_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RF0RE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LF0LE_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_03 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1LF0LC_1LC1RA_1RA1RD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_1RF0RC_1RC1LA_1LA1LD_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_1RF1LC_1RA0LF_0LD0RA_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_1LF1RC_1LA0RF_0RD0LA_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_05 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_1LE1LD_0RE0LA_0LC0RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LF_1RE1RD_0LE0RA_0RC0LA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_06 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_1LE1LD_0RE0LA_0LD0RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LF_1RE1RD_0LE0RA_0RD0LA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_07 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_1LF1LE_1RA0LC_1RC0RE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LG_1RF1RE_1LA0RC_1LC0LE_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_08 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_1RA1LE_0LF1LE_1RB0LC_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LG_1LA1RE_0RF1RE_1LB0RC_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_09 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LA_0LA0LE_0LF0LE_1LC1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RA_0RA0RE_0RF0RE_1RC1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_10 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LA_0LF1LE_1LD0LD_0RB0LF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RA_0RF1RE_1RD0RD_0LB0RF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_0LE0LD_1RE0RF_1LB0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_0RE0RD_1LE0LF_1RB0LG_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_12 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_0LE0LD_1RE0RF_1RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_0RE0RD_1LE0LF_1LA0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_13 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_0RA0LE_0LC1RF_0LD0RA_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_0LA0RE_0RC1LF_0RD0LA_1LG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_14 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_0RA1RE_1RD0LF_0LC1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_0LA1LE_1LD0RF_0RC1RF_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_15 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_1RF0LE_0LC0LE_1LG1LG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_1LF0RE_0RC0RE_1RG1RG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2147_16 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LE_1RF0LC_1LC0LD_1RA0RD_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RE_1LF0RC_1RC0RD_1LA0LD_1LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_17 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LE_1RF0RE_1RA0LF_1LC0RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RE_1LF0LE_1LA0RF_1RC0LG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_18 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LF_0RC0LE_0LC0LE_1RA1LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RF_0LC0RE_0RC0RE_1LA1RC_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_19 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_0LE0LD_1LF1LE_1RA1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_0RE0RD_1RF1RE_1LA1RF_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1LE0LE_0LF0LD_0RG0RB_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LA_1RE0RE_0RF0RD_0LG0LB_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RD_0LE0LC_1RE0RF_1LC1RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LD_0RE0RC_1LE0LF_1RC1LA_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_22 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RD_0LE0LC_1RE0RF_1LC1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LD_0RE0RC_1LE0LF_1RC1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RE_1LF0LC_0RF0LA_1RA1LD_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LE_1RF0RC_0LF0RA_1LA1RD_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2147_24 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RE_1LF0LC_0RF0LD_1RA1LD_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LE_1RF0RC_0LF0RD_1LA1RD_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
