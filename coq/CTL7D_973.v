(* CTL7D_973.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 973) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_973_00 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0LA_1LE1LB_1RA0LF_0LD0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD0RA_1RE1RB_1LA0RF_0RD0RF_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_01 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LC0LD_1LE0LF_1RA1LE_0RB1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RC0RD_1RE0RF_1LA1RE_0LB1RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_02 : ~halts (TM_from_str "1RB0RE_0RC1LF_0LD1LF_1LE0LG_1RA0LB_1LC0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_0RD1RF_1RE0RG_1LA0RB_1RC0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_03 : ~halts (TM_from_str "1RB0RE_0RC1LG_1RD1RC_1RE0LA_1RF0LE_1LB1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1LD1LC_1LE0RA_1LF0RE_1RB1RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_04 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RB_0LE1LD_0LG0LF_1LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1LB_0RE1RD_0RG0RF_1RD1RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_05 : ~halts (TM_from_str "1RB0RE_1LB1LC_1RD1RA_0LB1RE_0RF0LC_0RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1LD1LA_0RB1LE_0LF0RC_0LB0RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_06 : ~halts (TM_from_str "1RB0RE_1LC---_1LE0LD_1LC1LD_0RF1RG_0RF1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE0RD_1RC1RD_0LF1LG_0LF1LA_0RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_07 : ~halts (TM_from_str "1RB0RE_1LC---_1RE1RD_0RG1LA_0LF1LE_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LE1LD_0LG1RA_0RF1RE_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_08 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LE1LD_1LB1LC_1RF0LF_1RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0RE1RD_1RB1RC_1LF0RF_1LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_09 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RE0LD_1LB0LF_1LD0RF_1LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LE0RD_1RB0RF_1RD0LF_1RG1RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_10 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RG1LD_1RA0LF_0RC0LD_1LD0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LG1RD_1LA0RF_0LC0RD_1RD0RD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_11 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_---1LB_1RF0RC_0RA1LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LE1LD_---1RB_1LF0LC_0LA1RG_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LF0LD_0LE0LC_1RA0RE_1RE0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RF0RD_0RE0RC_1LA0LE_1LE0RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LC_1RF---_0RC1RG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB0RC_1LF---_0LC1LG_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_14 : ~halts (TM_from_str "1RB0RE_1LC0RC_---1LD_1RA0LG_1RA0RF_0LG0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_---1RD_1LA0RG_1LA0LF_0RG0RG_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_973_15 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LG1LD_1RC1LE_1RA1LF_1RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RG1RD_1LC1RE_1LA1RF_1LG0RC_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LC_1RE0LG_1LE0LB_1RF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD1RC_1LE0RG_1RE0RB_1LF0LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF1RB_0LB0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF1LB_0RB0LG_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_1RA1LF_0RB0RF_0LG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_1LA1RF_0LB0LF_0RG0RF_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA1LD_1LB0LC_1RF0LB_0RG0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA1RD_1RB0RC_1LF0RB_0LG0LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LG_1RF---_0LB0LF_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RG_1LF---_0RB0RF_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1LD_0LE0LC_1RA1RB_1LD1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RF1RD_0RE0RC_1LA1LB_1RD1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LA1LF_0RG0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RA1RF_0LG0LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE0RD_1RF0LE_0RA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE0LD_1LF0RE_0LA1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_973_24 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD1RA_1RE0LD_1RF---_1LG0RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD1LA_1LE0RD_1LF---_1RG0LB_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
