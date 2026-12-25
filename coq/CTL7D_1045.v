(* CTL7D_1045.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1045) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1RB0LB_1RF0RB_0RD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1LB0RB_1LF0LB_0LD1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_1LE0LE_0RA1RG_---1RB_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_1RE0RE_0LA1LG_---1LB_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_02 : ~halts (TM_from_str "1RB1LD_0LC0RC_---1LD_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_---1RD_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_03 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_1LA---_0LG0LA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_1RA---_0RG0RA_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_04 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE1RG_1LD0RF_---1RC_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE1LG_1RD0LF_---1LC_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_05 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RC1RD_1LA0RD_0RD0LF_0LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RE_1LC1LD_1RA0LD_0LD0RF_0RB0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_06 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA0LD_0LE0RE_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA0RD_0RE0LE_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_07 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RF_1LE1RE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LF_1RE1LE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_08 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RD1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LD1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1LC1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1RC1RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_10 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD0RE_1LA0LA_1RF---_0RC1RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RD0LE_1RA0RA_1LF---_0LC1LG_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_11 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0LD_1RE1LA_1RC0RA_0RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0RD_1LE1RA_1LC0LA_0LG1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_12 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RD_1RE0LG_---0RF_1RC1LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LD_1LE0RG_---0LF_1LC1RA_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_13 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD1LC_1LE0RE_1RF0LC_---0RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD1RC_1RE0LE_1LF0RC_---0LG_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_14 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RD_1RC0RF_1RD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE0LD_1LC0LF_1LD0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_15 : ~halts (TM_from_str "1RB1LD_1LC0LE_1LC1RD_1LA0LA_0RC1RF_1LF0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1RC1LD_1RA0RA_0LC1LF_1RF0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_16 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0RB0LF_0RC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0LB0RF_0LC0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_17 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0RB1LA_0RC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0LB1RA_0LC0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_18 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1LD_1RE0LA_---0RF_1RA0LG_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LA1RD_1LE0RA_---0LF_1LA0RG_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1045_19 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LF1LA_0RF0LE_1RF1LB_0RG0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RF1RA_0LF0RE_1LF1RB_0LG0RC_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_20 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RD0LC_1LE0RB_1LC0LE_0RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LD0RC_1RE0LB_1RC0RE_0LG1LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_21 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LD0RA_1RE1LC_1LG0RF_0RB---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RD0LA_1LE1RC_1RG0LF_0LB---_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_22 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD0LF_1LE1RF_0LB0LE_1RA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0LD0RF_1RE1LF_0RB0RE_1LA0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_23 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_0RB0LA_0RA0LF_0LG1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1RA1LE_0LB0RA_0LA0RF_0RG1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1045_24 : ~halts (TM_from_str "1RB1LD_1RC0LC_1RD0LB_1LC1RE_0RF0RC_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1LD0RB_1RC1LE_0LF0LC_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
