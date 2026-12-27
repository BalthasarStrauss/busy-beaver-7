(* CTL7D_4050.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4050) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LA_1RE0LB_1LA1RF_---1LG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RA_1LE0RB_1RA1LF_---1RG_0LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4050_01 : ~halts (TM_from_str "1RB1LC_1LB1LC_1RD1LF_1RA1RE_0RG0RC_0RB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RC_1LD1RF_1LA1LE_0LG0LC_0LB0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_02 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RD1LA_0RG0RE_1RF0LG_0RC1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_1LD1RA_0LG0LE_1LF0RG_0LC1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_03 : ~halts (TM_from_str "1RB1LC_1LC0LF_0RG1RD_0RC1RE_1LB1RC_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_0LG1LD_0LC1LE_1RB1LC_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1LE1RA_1RB1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1RE1LA_1LB1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1RB1RA_1RB1LF_---0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1LB1LA_1LB1RF_---0RG_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_06 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_0RG0RE_1LC1RA_0LE0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_0LG0LE_1RC1LA_0RE0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LF0LD_1RE0LE_0RB1LG_1RB0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_0RF0RD_1LE0RE_0LB1RG_1LB0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD1LC_0LE0LD_1RE0RF_1LB1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD1RC_0RE0RD_1LE0LF_1RB1LG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_09 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LE_1LA0RF_0LG0LC_1RG1LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RE_1RA0LF_0RG0RC_1LG1RC_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_10 : ~halts (TM_from_str "1RB1LC_1RC1LB_1RD1LE_0RE0LC_1LF0RD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1LD1RE_0LE0RC_1RF0LD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_11 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_1LA0LC_0RA0RF_1RG0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD1LE_1RA0RC_0LA0LF_1LG0LC_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_12 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0RD_1RF0LE_1LA1RC_---0RG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0LD_1LF0RE_1RA1LC_---0LG_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_13 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LD_1LE0RA_1RF0LC_1LB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RD_1RE0LA_1LF0RC_1RB1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_14 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RD_0LE0RA_0LF0RB_0RA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LD_0RE0LA_0RF0LB_0LA1RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_15 : ~halts (TM_from_str "1RB1LD_0LC---_0RD0RD_1LE1RG_0LF0LE_1RF1LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LD0LD_1RE1LG_0RF0RE_1LF1RA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_16 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LA_1RA0LD_0RG0RE_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RA_1LA0RD_0LG0LE_0LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_17 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1LG0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_18 : ~halts (TM_from_str "1RB1LD_0RC1LC_1LA0LD_0LE0RE_1RF0LF_1RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RC_1RA0RD_0RE0LE_1LF0RF_1LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_19 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LC_0RF1LE_0LC0RD_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RC_0LF1RE_0RC0LD_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_20 : ~halts (TM_from_str "1RB1LD_1LC---_1LA0LD_1RE0RF_1RC1LG_1RE0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RA0RD_1LE0LF_1LC1RG_1LE0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_21 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LG0RA_1RE0LB_0RF1LE_1RC0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RG0LA_1LE0RB_0LF1RE_1LC0RD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_22 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LC_0RB0LE_1RA0LA_0LG0RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RC_0LB0RE_1LA0RA_0RG0LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4050_23 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE0LD_1LA0RF_0RA0LF_1RD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RE0RD_1RA0LF_0LA0RF_1LD0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4050_24 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1LB_0LE0RF_1RA0LB_0RG1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA1RB_0RE0LF_1LA0RB_0LG1LD_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
