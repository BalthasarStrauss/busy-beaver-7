(* CTL7D_691.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 691) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_00 : ~halts (TM_from_str "1RB0RF_0LC1RC_---0RD_1LE1LF_0RA1RG_1LG1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_---0LD_1RE1RF_0LA1LG_1RG1LA_1RD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_01 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RG0RD_1LE0RF_1LA0LD_1LD1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_0LG0LD_1RE0LF_1RA0RD_1RD1LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_02 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RA1LD_1LE0LC_0LC0LE_0RG---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LA1RD_1RE0RC_0RC0RE_0LG---_0LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_03 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RD0LB_1LE0LG_---1LA_1LG1RA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LD0RB_1RE0RG_---1RA_1RG1LA_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_04 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_691_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LE0RD_1LB1LG_0RE1LF_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RE0LD_1RB1RG_0LE1RF_1LA0RD_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LA0RD_1LC0LF_0RC0RB_1LD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RA0LD_1RC0RF_0LC0LB_1RD0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LB_0RB0LB_0RA0RG_1RE---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1RB_0LB0RB_0LA0LG_1LE---_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LE1LD_1LC0LC_1RF0RG_---1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RE1RD_1RC0RC_1LF0LG_---1LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_09 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RF1LD_1LE0LB_1LC0RA_0RG1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1LF1RD_1RE0RB_1RC0LA_0LG1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_10 : ~halts (TM_from_str "1RB0RF_0LC1RF_---1LD_1LE1RB_0LF0LG_0RA1RD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_---1RD_1RE1LB_0RF0RG_0LA1LD_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_11 : ~halts (TM_from_str "1RB0RF_0LC1RF_0LD1LC_1RE0LC_0RA0RB_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_0RD1RC_1LE0RC_0LA0LB_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_691_12 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RA1LD_1LE0LC_1LC1RE_1RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1LA1RD_1RE0RC_1RC1LE_1LE1LG_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_13 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RB1LD_1LE1LC_1RA0LC_0RC1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_1LB1RD_1RE1RC_1LA0RC_0LC1LE_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_14 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LD_1LE0LC_1RA0LD_1RG0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RD_1RE0RC_1LA0RD_1LG0RD_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_15 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LE_1RE0LD_1LF1RG_1LD1LF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RE_1LE0RD_1RF1LG_1RD1RF_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_16 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1LF_1RE1RA_1LC1RG_1LE1LD_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD1RF_1LE1LA_1RC1LG_1RE1RD_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_17 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE1LD_1RF0LE_1RC1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE1RD_1LF0RE_1LC1RG_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_18 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE1LF_1RC1RE_0LA0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE1RF_1LC1LE_0RA0RG_0RD0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_19 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1RE1LA_1LF1LC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1LE1RA_1RF1RC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_20 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RG_0LE1LA_1RA1LF_0LG1LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LG_0RE1RA_1LA1RF_0RG1RG_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_691_21 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LF_0LE1LC_1RE0LF_1LC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RF_0RE1RC_1LE0RF_1RC0LG_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_22 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_1RE0LG_1LD1LC_1RD0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_1LE0RG_1RD1RC_1LD0RC_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_23 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RA_1RE0LG_1LD1LC_1RD0LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LA_1LE0RG_1RD1RC_1LD0RE_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_691_24 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_1LE0LG_1RA0LD_1RE0RD_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LE_1RE0RG_1LA0RD_1LE0LD_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
