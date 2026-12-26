(* CTL7D_1763.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1763) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_00 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RA1RD_1LA1LF_0RB0LD_1LG0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1LA1LD_1RA1RF_0LB0RD_1RG0RE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_01 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD1RE_0LA0LB_0RD1RF_1RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD1LE_0RA0RB_0LD1LF_1LG0RA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_02 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RC_1LB0RC_0RE0LF_1LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LC_1RB0LC_0LE0RF_1RG0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_03 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1LE1RG_1LA1LE_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1RE1LG_1RA1RE_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_04 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0RE_1LE1RG_1RC1LF_0LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0LE_1RE1LG_1LC1RF_0RA1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_05 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1RC_1RE0LG_1LF---_0LA0LF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1LC_1LE0RG_1RF---_0RA0RF_1RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_06 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1LE_0LA---_1RF0LF_1LC1RG_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1RE_0RA---_1LF0RF_1RC1LG_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_07 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_1RB0LG_0RF0RA_1LG---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_1LB0RG_0LF0LA_1RG---_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_08 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RC_1RE1LF_1RA1LF_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LC_1LE1RF_1LA1RF_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_09 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1RA0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1LA0RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_10 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RE_1RC1LD_---1RF_1RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LE_1LC1RD_---1LF_1LC0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_11 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1LE1LF_1LB1RD_---1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1RE1RF_1RB1LD_---1RG_0RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_12 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RC1LE_0LA1LF_1LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LC1RE_0RA1RF_1RG0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_13 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD1LC_1LE1LD_0RB0LE_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD1RC_1RE1RD_0LB0RE_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_14 : ~halts (TM_from_str "1RB1LA_1LA0RC_0LE0LD_1LC1LE_1LF---_0RG0LA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0RE0RD_1RC1RE_1RF---_0LG0RA_0LB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1763_15 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RG0RD_1LE0RE_0LF---_0RA1LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_0LG0LD_1RE0LE_0RF---_0LA1RG_1LF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_16 : ~halts (TM_from_str "1RB1LA_1LC0LD_0LA0RA_0RA1LE_1RF0LG_0RB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_0RA0LA_0LA1RE_1LF0RG_0LB1LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LG1LD_1LE0LF_1LF0LD_0RB1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0RG1RD_1RE0RF_1RF0RD_0LB1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LA1LD_1LE1LC_1LB0LF_1LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RA1RD_1RE1RC_1RB0RF_1RD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1LA1RE_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1RA1LE_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1RC1RC_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1LC1LC_1RA0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_21 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LA0RE_---1LF_0LG0RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RA0LE_---1RF_0RG0LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_22 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RA0LE_1LA0LF_---1LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LA0RE_1RA0RF_---1RG_1LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_23 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RA0RE_---1LF_0LG0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LA0LE_---1RF_0RG0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1763_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RB1RE_---1LF_0LG0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LB1LE_---1RF_0RG0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
