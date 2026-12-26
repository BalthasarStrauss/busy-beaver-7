(* CTL7D_1295.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1295) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LC_0LE0RG_0LB1LA_0RC---_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LD0RC_0RE0LG_0RB1RA_0LC---_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD0LC_1RE1LG_1LD0RF_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LD0RC_1LE1RG_1RD0LF_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RE1LD_1RE0LA_---1RB_1LA0RC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LE1RD_1LE0RA_---1LB_1RA0LC_0RF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_03 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_04 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_05 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_06 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LD0RC_1RE0LF_0RB---_0LB1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RD0LC_1LE0RF_0LB---_0RB1RG_1LD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_07 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LE1LD_1LC0LC_0RF1RB_---1RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1RE1RD_1RC0RC_0LF1LB_---1LB_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_08 : ~halts (TM_from_str "1RB1LG_1RC---_0LD1RF_0LA1LE_1LB1LD_1LC0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0RD1LF_0RA1RE_1RB1RD_1RC0LG_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_09 : ~halts (TM_from_str "1RB1LG_1RC---_0RD0LG_1RE1RC_1RF0RB_1RG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD0RG_1LE1LC_1LF0LB_1LG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_10 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LG_1RE0LG_1RF0RG_1LA1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RG_1LE0RG_1LF0LG_1RA1LA_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_11 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_0LE0RF_0LF1RG_0LB0LA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_0RE0LF_0RF1LG_0RB0RA_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_12 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RE_0LF0LA_1RC0LA_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LE_0RF0RA_1LC0RA_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_13 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RE_0LF0LA_1RC1RD_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LE_0RF0RA_1LC1LD_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_14 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RE_0LF0LA_1RC1RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LE_0RF0RA_1LC1LD_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_15 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RE_0LF0LA_1RC1RG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LE_0RF0RA_1LC1LG_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_16 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE0LA_0LF0RF_0RB0LA_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LE_1RE0RA_0RF0LF_0LB0RA_1RE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_17 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE0RF_1LF0RF_0LB0LA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LE_1RE0LF_1RF0LF_0RB0RA_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_18 : ~halts (TM_from_str "1RB1LG_1RC---_1LC1RD_1RA0RE_0RF0RG_1LF0LC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RC1LD_1LA0LE_0LF0LG_1RF0RC_0RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_19 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_0LA1LD_1RF0RD_1RA0LF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LE_0RA1RD_1LF0LD_1LA0RF_1LC1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_20 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_0LE1LD_1RF0LG_1RA0LF_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LE_0RE1RD_1LF0RG_1LA0RF_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_21 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1LF_0RC0RE_1LC1RF_1LA1RD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1RF_0LC0LE_1RC1LF_1RA1LD_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_22 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RA_0LE0LD_1RF1LE_0RB1RF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LA_0RE0RD_1LF1RE_0LB1LF_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_23 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RC_1RE0LD_1LF0LB_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LC_1LE0RD_1RF0RB_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1295_24 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LA_0RE1RE_1LF1RD_1LA0RC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RA_0LE1LE_1RF1LD_1RA0LC_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
