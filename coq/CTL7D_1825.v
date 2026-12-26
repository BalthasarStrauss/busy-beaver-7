(* CTL7D_1825.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1825) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0RD_0RE---_1LF1LA_1LG0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0LD_0LE---_1RF1RA_1RG0RG_0RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LA_1LE0LF_1RC1LD_0LG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RA_1RE0RF_1LC1RD_0RG1RE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_02 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LA_1LE0RF_1RC1LF_0LD0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RA_1RE0LF_1LC1RF_0RD0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_03 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RG_1LE0LE_0LF0LD_1RB0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LG_1RE0RE_0RF0RD_1LB0RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RA_0RA---_1LF1RD_0LG0LF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LA_0LA---_1RF1LD_0RG0RF_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_05 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RC_1RA0LG_1LF1RE_0LB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1LC_1LA0RG_1RF1LE_0RB1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_06 : ~halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LB1RE_---1RF_1LG0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1LD0RA_1RB1LE_---1LF_1RG0LG_1RB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_07 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0RD1LE_1LF1LG_0LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0LD1RE_1RF1RG_0RA1RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_08 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LF_1LC1LF_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RF_1RC1RF_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RG0RE_0RF0LD_---0LA_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LD_1RC0RA_1LG0LE_0LF0RD_---0RA_1RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1825_10 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD0LF_1LA---_0LC0RA_1RE1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LE_0LD0RF_1RA---_0RC0LA_1LE1RG_1RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_11 : ~halts (TM_from_str "1RB1LA_1LA0RC_---0RD_1LE1RE_0LF0RG_1LD0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_---0LD_1RE1LE_0RF0LG_1RD0RA_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_12 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LE1RD_1RB0RC_1LB1LF_1LG1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RE1LD_1LB0LC_1RB1RF_1RG1RE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_13 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LD0LC_1RA0LB_1LG1RF_0RE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RE_1RD0RC_1LA0RB_1RG1LF_0LE1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RA0LD_1RE0LE_0RB1LG_0RD1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1LA0RD_1LE0RE_0LB1RG_0LD1LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_15 : ~halts (TM_from_str "1RB1LA_1LC0LG_1LA1RD_0RB1LE_---0LF_1RD0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_1RA1LD_0LB1RE_---0RF_1LD0RD_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1LE0LF_0RD1RC_1LA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1RE0RF_0LD1LC_1RA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_17 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RA0LE_1LA0LF_---1LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LA0RE_1RA0RF_---1RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_18 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LF0RD_---1LE_1LC0LG_1RD1RD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RF0LD_---1RE_1RC0RG_1LD1LD_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE0LA_0LB0LF_1LC0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE0RA_0RB0RF_1RC0RG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_20 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD0LC_0RE1RG_0LA1RF_1LG---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD0RC_0LE1LG_0RA1LF_1RG---_1LE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_21 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_0RA1LF_1LB0RA_1LG---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_0LA1RF_1RB0LA_1RG---_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_22 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0RD_0LE1LB_0RA0LF_0LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0LD_0RE1RB_0LA0RF_0RA1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_23 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RD0LC_1RE0LA_1RF1RA_1LD1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LD0RC_1LE0RA_1LF1LA_1RD1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1825_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_1RE1LG_1LF0LC_1LD1RA_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_---0RD_1LE1RG_1RF0RC_1RD1LA_1RE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
