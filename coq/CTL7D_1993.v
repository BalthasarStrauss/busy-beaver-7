(* CTL7D_1993.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1993) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA0RD_0RG1LE_1LB1RD_1RC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RA0LD_0LG1RE_1RB1LD_1LC0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD0LD_1RE0LC_1RB0RD_1RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RD0RD_1LE0RC_1LB0LD_1LA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1993_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RA1LD_0LE1LC_1LA1LD_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LA1RD_0RE1RC_1RA1RD_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_1LA0RB_1LC0LA_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_1RA0LB_1RC0RA_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_1RG0LA_0LF0RD_1RC0LD_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_1LG0RA_0RF0LD_1LC0RD_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_05 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_1RB1LD_1RA1LF_0LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_1LB1RD_1LA1RF_0RC0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_06 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_07 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD1LC_1RE1RF_1LF1RA_---1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_0LD1RC_1LE1LF_1RF1LA_---1RG_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RF_1LA0LA_1RA0LA_0RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LF_1RA0RA_1LA0RA_0LD1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RF_1LE1LE_1LA0LD_1RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LF_1RE1RE_1RA0RD_1LG---_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0LG_---1LA_1LF0LG_1RA1RF_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0RG_---1RA_1RF0RG_1LA1LF_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RC1LE_1LD1LA_1RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1LC1RE_1RD1RA_1LA1LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RE_1LE1RF_1RB1LF_0RG1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LE_1RE1LF_1LB1RF_0LG1RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RG_1RE0RE_1LA0LF_1LB1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LG_1LE0LE_1RA0RF_1RB1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_1RB1LA_1RF0LC_1LD---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LG_1LB1RA_1LF0RC_1RD---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_15 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_0RG0LA_1LA0LA_1RB---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_0LG0RA_1RA0RA_1LB---_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LB_1LA---_0LF1LE_1RA0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RB_1RA---_0RF1RE_1LA0RG_1LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_17 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE0RF_1LA0LB_0RG0RA_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD---_1RE0LF_1RA0RB_0LG0LA_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1993_18 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD0RB_0LE0RF_1LA0LD_1RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD0LB_0RE0LF_1RA0RD_1LE0LG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_1LE0LE_1LC1LA_0RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD0LF_1RE0RE_1RC1RA_0LA0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RB_1RB1LE_1LA0LA_0RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LB_1LB1RE_1RA0RA_0LC0LG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LF_1LE1LE_1LA0LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RF_1RE1RE_1RA0RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RB1LE_1LA0LE_0RE0RG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LB1RE_1RA0RE_0LE0LG_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_23 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0LC_1RE0RF_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD0RC_1LE0LF_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1993_24 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RA0LD_1RE1LC_1RA0LC_0LG1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_0LA0RD_1LE1RC_1LA0RC_0RG1RF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
