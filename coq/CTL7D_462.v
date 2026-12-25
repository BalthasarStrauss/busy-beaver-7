(* CTL7D_462.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 462) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RA_1LE0LA_0RD1RF_1LD1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LA_1RE0RA_0LD1LF_1RD1LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RB_1RE---_1LF1RA_1LB0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LB_1LE---_1RF1LA_1RB0RG_1RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RE_1LE1LA_0LA1LE_---1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LE_1RE1RA_0RA1RE_---1RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1LG_1LE---_1LF1LE_1LA0LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1RG_1RE---_1RF1RE_1RA0RC_1LA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_462_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RA_0RE0LE_1LF0RF_0LA1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LA_0LE0RE_1RF0LF_0RA1RA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_05 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RE_1LE0RB_1RC0LA_0RF1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LE_1RE0LB_1LC0RA_0LF1RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RE_1LE0RB_1RC0LA_0RF1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LE_1RE0LB_1LC0RA_0LF1RA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD0RA_---1LE_0RC0LB_0RG0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD0LA_---1RE_0LC0RB_0LG0RG_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RC_0LE0LA_1LD1LG_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LC_0RE0RA_1RD1RG_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RE_1RE1RG_1LE0LA_0LA1LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD0LE_1LE1LG_1RE0RA_0RA1RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1LE_1RE0RG_0RF0LB_1LA---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD1RE_1LE0LG_0LF0RB_1RA---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1LF_1RE0RG_0RF---_1LA0LB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD1RF_1LE0LG_0LF---_1RA0RB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RC_0RE1RA_1LE0LF_---1LG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD1LC_0LE1LA_1RE0RF_---1RG_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_---0LE_1LA1LA_0LD0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_---0RE_1RA1RA_0RD0RG_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_---0LE_1LF1LA_1RB0LG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_---0RE_1RF1RA_1LB0RG_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_1LE0LD_1LA0LC_1LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_1RE0RD_1RA0RC_1RA0RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_16 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_1RF1LE_1LA1LC_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_1LF1RE_1RA1RC_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_17 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RB_0LE1LE_1LA1LD_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1LD0LB_0RE1RE_1RA1RD_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_462_18 : ~halts (TM_from_str "1RB0LF_1RC1LC_0LD0RE_1LA0RE_1RF0LG_1LE0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0RD0LE_1RA0LE_1LF0RG_1RE0LB_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_19 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_20 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_21 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_22 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_1RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_23 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_1RD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_462_24 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD0LB_1LE0LA_0LA1LF_---1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD0RB_1RE0RA_0RA1RF_---1RG_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
