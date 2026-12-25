(* CTL7D_328.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 328) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LD1LC_0RA0RF_1LF1LC_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RD1RC_0LA0LF_1RF1RC_1LG0RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_01 : ~halts (TM_from_str "1RB0LE_0LC1RE_---0RD_1LA1RD_0RF0LG_1LG1RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_---0LD_1RA1LD_0LF0RG_1RG1LC_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0RG_1RF0LE_1RD---_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0LG_1LF0RE_1LD---_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_03 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD1LC_0RB0LA_0RF1RE_1LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_1RD1RC_0LB0RA_0LF1LE_1RC1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_04 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RE0RD_1RC---_1LF0LG_1RG0LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_1LE0LD_1LC---_1RF0RG_1LG0RF_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1LD_1LE0RF_1LA1LG_0RC1RG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_---1RD_1RE0LF_1RA1RG_0LC1LG_1LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1RD_1LA0RA_1LD1LE_1RG1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_---1LD_1RA0LA_1RD1RE_1LG1LG_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_07 : ~halts (TM_from_str "1RB0LE_0LC1RG_0LG0RD_1LE1RC_1LF1LD_1LA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_0RG0LD_1RE1LC_1RF1RD_1RA1RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_08 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LE1RD_1RE0RA_1LF0RC_1LD1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RE1LD_1LE0LA_1RF0LC_1RD1RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_09 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD1LC_1RF1RA_---0LF_0RG0LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD1RC_1LF1LA_---0RF_0LG0RD_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_0RE1LC_1RF0LG_1LD0RC_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_0LE1RC_1LF0RG_1RD0LC_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RA_0RE1LC_1RF0LG_1LD0RC_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LA_0LE1RC_1LF0RG_1RD0LC_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_328_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RG_0RE0RD_1LF0RF_0LA0LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LG_0LE0LD_1RF0LF_0RA0RD_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_13 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0LF_1RE1RA_0RF0LD_1LG1LB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0RF_1LE1LA_0LF0RD_1RG1RB_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_14 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RF_1RE0LB_1LF0LG_0LA0LE_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0LF_1LE0RB_1RF0RG_0RA0RE_0RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_15 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1LF_1LE1LB_0LA0LC_1RC1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1RF_1RE1RB_0RA0RC_1LC1LG_1LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_16 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1LF_1LE1LF_0LA0LC_1RC1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1RF_1RE1RF_0RA0RC_1LC1LG_1LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_17 : ~halts (TM_from_str "1RB0LE_0RC---_1LC0LD_1RD0RE_1LF1RF_0LA1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RC0RD_1LD0LE_1RF1LF_0RA1LG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_18 : ~halts (TM_from_str "1RB0LE_0RC---_1LC1RD_0RD0LA_1LF0LG_1RC0RE_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RC1LD_0LD0RA_1RF0RG_1LC0LE_1RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_1LE0RF_1LA1LF_1LG0LA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LC_1RE0LF_1RA1RF_1RG0RA_0RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RE_0LA0RG_1RF0LD_1LD1RA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LE_0RA0LG_1LF0RD_1RD1LA_1RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RF_1RE0LA_1LD1LC_1RB0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LF_1LE0RA_1RD1RC_1LB0LG_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_22 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1LE0LG_1RF0LD_1LC0RB_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1RE0RG_1LF0RD_1RC0LB_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_23 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1RE1RB_1LC0LF_0RG0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1LE1LB_1RC0RF_0LG0RG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_328_24 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1RE1RB_1LC0LF_1LC0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1LE1LB_1RC0RF_1RC0RG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
