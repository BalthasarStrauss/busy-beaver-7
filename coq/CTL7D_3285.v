(* CTL7D_3285.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3285) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_00 : ~halts (TM_from_str "1RB1RF_0LC1LG_---1LD_1LE1LB_1RF0LE_1LC0RA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RG_---1RD_1RE1RB_1LF0RE_1RC0LA_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_01 : ~halts (TM_from_str "1RB1RF_0RC1RE_1RD0RE_0LB1RD_1LF---_1RA0LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1LD0LE_0RB1LD_1RF---_1LA0RG_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_02 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RF0RD_0RE1RB_1LC---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1LC_1LF0LD_0LE1LB_1RC---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_03 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RF0RD_1RE1RB_0LA---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1LC_1LF0LD_1LE1LB_0RA---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_04 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RE0LD_0RB0LC_0RA1LD_0RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1LE0RD_0LB0RC_0LA1RD_0LG0RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD1LC_---1RE_1RA0LF_1RA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LD1RC_---1LE_1LA0RF_1LA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_1RE0LE_0RF1LB_1LG1RE_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---0RD_1LE0RE_0LF1RB_1RG1LE_1LG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_1RE0LE_1RF1LC_1LG0LB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---0RD_1LE0RE_1LF1RC_1RG0RB_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_08 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RD0LB_---1LE_1LB0RA_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LD0RB_---1RE_1RB0LA_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE1LD_0LC0LD_1RF1LC_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE1RD_0RC0RD_1LF1RC_1LG0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE1LD_0LC1LB_1RF0RD_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE1RD_0RC1RB_1LF0LD_1LG0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_11 : ~halts (TM_from_str "1RB1RF_1LC1RD_0LE1LA_1RG0RE_0RB1LA_---0LE_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0RE1RA_1LG0LE_0LB1RA_---0RE_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_12 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_1LE0LE_1RF0LD_1RG1LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LG_1RE0RE_1LF0RD_1LG1RF_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1RA1LE_1LD0LE_0RG1RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1LA1RE_1RD0RE_0LG1LG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_14 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1RA1LE_1RG0RF_1LC0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1LA1RE_1LG0LF_1RC0RG_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3285_15 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RG_1RC1LE_1RG1LF_1LD0LE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LG_1LC1RE_1LG1RF_1RD0RE_1LA0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_16 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD---_1LE1LE_1RA0LB_0RG0RD_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD---_1RE1RE_1LA0RB_0LG0LD_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_17 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD---_1LE1LD_0LF1LF_0RG0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD---_1RE1RD_0RF1RF_0LG0RD_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_18 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LF_1RA0LE_1RA0LF_1RD1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RF_1LA0RE_1LA0RF_1LD1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_19 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LB_1RE0LC_0RD1RF_1LF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_0RD1RB_1LE0RC_0LD1LF_1RF1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3285_20 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RE_1RF1LB_1RC0LE_0RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1LE_1LF1RB_1LC0RE_0LA0LG_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_21 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0LE_0RA0LE_1LC1LD_0RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0RE_0LA0RE_1RC1RD_0LG---_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_22 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD1RA_1LE0LD_1LB1LG_1LG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD1LA_1RE0RD_1RB1RG_1RG---_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_23 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1LD_1LE0LD_1LB0RC_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF1RD_1RE0RD_1RB0LC_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3285_24 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1LE0LD_1RF0LF_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LB_1RE0RD_1LF0RF_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
