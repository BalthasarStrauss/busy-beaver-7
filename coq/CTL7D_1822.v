(* CTL7D_1822.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1822) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_00 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0LD_0RE1LG_1LF0LB_1LA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1LD0RD_0LE1RG_1RF0RB_1RA0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_01 : ~halts (TM_from_str "1RB0RF_0RC1RD_1RD0RA_1LE1RA_1LC0LE_0LD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1LD0LA_1RE1LA_1RC0RE_0RD1LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_02 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD1LE_0LC1LF_1LC0LC_0RG1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD1RE_0RC1RF_1RC0RC_0LG1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD0RC_1LE0LC_1RA0LD_1RE0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD0LC_1RE0RC_1LA0RD_1LE0LD_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE0LE_1RA1LD_---0LG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE0RE_1LA1RD_---0RG_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0LD_1RE0LC_1LD0RA_1LD1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF0RD_1LE0RC_1RD0LA_1RD1RG_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE1LE_1LC1RA_0RC1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE1RE_1RC1LA_0LC1LG_1RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_---1LD_0LE0RA_1RF0LD_0RG1RE_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_---1RD_0RE0LA_1LF0RD_0LG1LE_1RG1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1822_08 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RA0RD_1LA0RE_1LD1RA_0LG---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LA0LD_1RA0LE_1RD1LA_0RG---_1LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_0RE0LA_1RE1LB_1LA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_0LE0RA_1LE1RB_1RA1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF1LD_1LE0RC_0RA0LD_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF1RD_1RE0LC_0LA0RD_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_12 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RE1LD_0LC1RF_1LB1RA_1LG0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LE1RD_0RC1LF_1RB1LA_1RG0LD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD0LD_1LE1LB_1LF0LC_0RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD0RD_1RE1RB_1RF0RC_0LG1LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RA1LD_0LC0LG_1LG1RF_1LC1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LA1RD_0RC0RG_1RG1LF_1RC1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1822_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1RE1RG_1LF0RF_1RA0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD0RC_1LE1LG_1RF0LF_1LA0RB_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_16 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_0RE1LD_1LF0LA_1RA0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_0LE1RD_1RF0RA_1LA0RF_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1RE0LC_1LA0RD_1RD1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RB_1LE0RC_1RA0LD_1LD1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1LD_1RC1RE_0LB0LE_0RD---_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA1RD_1LC1LE_0RB0RE_0LD---_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_19 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LA0LD_1RE0LE_0RB0LG_0LE1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RA0RD_1LE0RE_0LB0RG_0RE1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_20 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LE0LD_1RA1LC_1LD1RE_0RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1RE0RD_1LA1RC_1RD1LE_0LG1LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_21 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1RE0LG_0LF0LA_1LA1RG_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1LE0RG_0RF0RA_1RA1LG_0LF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_22 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA1LD_1LB0LA_1LG1RA_1LB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA1RD_1RB0RA_1RG1LA_1RB1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_23 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LA1RD_0RC0LE_---1RC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RA1LD_0LC0RE_---1LC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1822_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF1LD_0RE0LC_0RA1LB_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF1RD_0LE0RC_0LA1RB_0LG0RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
