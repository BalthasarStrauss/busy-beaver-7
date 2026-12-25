(* CTL7D_456.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 456) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_1LE1LF_0RD0RG_1LA0LB_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---1RD_1RE1RF_0LD0LG_1RA0RB_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_01 : ~halts (TM_from_str "1RB0LF_1LC1LA_---0LD_0RE0LD_1LF1RE_1RG1LB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---0RD_0LE0RD_1RF1LE_1LG1RB_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_02 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0LC_1LE0LG_1RF---_1LG1RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD0RC_1RE0RG_1LF---_1RG1LE_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD1RD_0LE0RB_1LA0RC_0LG0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD1LD_0RE0LB_1RA0LC_0RG0LD_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE0RD_0LC0RB_1LA1LE_1LE0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE0LD_0RC0LB_1RA1RE_1RE0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RA1RD_1RE1RD_1LA1LG_1LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0LA1LD_1LE1LD_1RA1RG_1RA0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LC0RD_1LF1LA_0RC1RG_1LA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RC0LD_1RF1RA_0LC1LG_1RA0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB1LD_1LA0LE_1LC1RC_1LD1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LB1RD_1RA0RE_1RC1LC_1RD1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RA0LA_1LA0RC_1LG1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA0RD_0LA0RA_1RA0LC_1RG1RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF0LD_1LA1RC_0RA0RG_1RE0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF0RD_1RA1LC_0LA0LG_1LE0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF1LD_1LE0LC_1LC0RF_0RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF1RD_1RE0RC_1RC0LF_0LA1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_11 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD1RD_0LE0RC_0RA0LC_1LF1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD1LD_0RE0LC_0LA0RC_1RF1LG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LF1RD_1RE1LD_0RB1RE_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RF1LD_1LE1RD_0LB1LE_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1LE0LD_0LF1RA_0LG0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LA_1RE0RD_0RF1LA_0RG0RD_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1LE_0LE0RF_1LC1LD_1RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1RE_0RE0LF_1RC1RD_1LG1LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_456_15 : ~halts (TM_from_str "1RB0LF_1RC0LD_0LD0RB_1LB0LE_1RA1LA_1RB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0RD0LB_1RB0RE_1LA1RA_1LB1RG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_16 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0LE_1LE1LD_1RG0RA_1LC0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0RE_1RE1RD_1LG0LA_1RC0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_17 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1LF_1RE1RG_1LF0RA_1RG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1RF_1LE1LG_1RF0LA_1LG0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_18 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RE_0RA1LE_0LA0LD_---1LG_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0LE_0LA1RE_0RA0RD_---1RG_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_19 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD0RG_1RG1LE_0RB0LB_0LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD0LG_1LG1RE_0LB0RB_0RD---_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_20 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RE_1RA0LC_0RA---_1LG0RD_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LE_1LA0RC_0LA---_1RG0LD_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_21 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RG_0LE0LD_1RE0RB_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LG_0RE0RD_1LE0LB_1RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_22 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RD_1RE1RA_1LA0RG_1LC1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LD_1LE1LA_1RA0LG_1RC1RB_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_23 : ~halts (TM_from_str "1RB0LF_1RC0LG_0LD---_1LD0RE_1LF1RB_1LA0LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0RD---_1RD0LE_1RF1LB_1RA0RA_1LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_456_24 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0LB_1LE0RG_1LA---_1RC0LC_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0RB_1RE0LG_1RA---_1LC0RC_1RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
