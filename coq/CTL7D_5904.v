(* CTL7D_5904.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5904) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_00 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LG1LD_1RA0LF_---0RF_1LA0RA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RG1RD_1LA0RF_---0LF_1RA0LA_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_0RE0LF_1LD1RA_1LC1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LE0RD_0LE0RF_1RD1LA_1RC1LF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RG0LD_1LE0LA_0RF1RA_1LF0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LG0RD_1RE0RA_0LF1LA_1RF0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_1LD1RA_0LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_1RD1LA_0RB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_04 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RE0LD_0RC0LG_1RA1LF_0RA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LE0RD_0LC0RG_1LA1RF_0LA0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF0LD_1LA1LE_---0RB_0LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RF0RD_1RA1RE_---0LB_0RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_06 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RC_0LF0RA_0RC0RB_0LG0LD_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LC_0RF0LA_0LC0LB_0RG0RD_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0LC_1RA1LC_1LF0RE_1RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0RC_1LA1RC_1RF0LE_1LG1RG_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_08 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1LB0LD_0RG0LF_1RC0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1RD0LA_1RB0RD_0LG0RF_1LC0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_09 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LC1LD_0LA1LE_1RA0LF_0RA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RC1RD_0RA1RE_1LA0RF_0LA1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RE0RD_0RB---_1LE1RA_1LG0LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1LE0LD_0LB---_1RE1LA_1RG0RF_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_11 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD1RC_1RE0LB_1LB---_1LF0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1LD1LC_1LE0RB_1RB---_1RF0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD1RG_1RE0LE_1LF1RC_1LC1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD1LG_1LE0RE_1RF1LC_1RC1RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_13 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RE0LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LE0RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_14 : ~halts (TM_from_str "1RB1RF_0RC1LG_1LD0RF_0LD1RE_1RF---_0RB0RD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1RD0LF_0RD1LE_1LF---_0LB0LD_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_15 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_1LE---_0LC0LE_0RG1RE_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_1RE---_0RC0RE_0LG1LE_1LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_17 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1RE0LE_0LB1RE_1RA0LG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---0RD_1LE0RE_0RB1LE_1LA0RG_1LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5904_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LB1LD_0RE0RA_1RA1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_1RB1RD_0LE0LA_1LA1LE_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD1LB_1RB0RE_---1RA_0LE1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LD1RB_1LB0LE_---1LA_0RE1LD_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_20 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD1LB_1RB0RE_---1RA_1RB1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LD1RB_1LB0LE_---1LA_1LB1LD_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_21 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1LG1RE_0RA0RC_0RD1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1RG1LE_0LA0LC_0LD1LC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_22 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RC1RE_0RA0RC_0RG---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LC1LE_0LA0LC_0LG---_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_23 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RA1LD_0LE0LC_0RC0RG_0RE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LA1RD_0RE0RC_0LC0LG_0LE0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5904_24 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RE_1LG1LC_---1LF_0RD1RB_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LE_1RG1RC_---1RF_0LD1LB_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
