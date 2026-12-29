(* CTL7D_6453.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6453) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_00 : ~halts (TM_from_str "1RB---_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_01 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1LG_1LE1LA_0LE0RF_1RD1LA_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1RG_1RE1RA_0RE0LF_1LD1RA_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RG_1LE0LA_0LC0RF_0RB1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LG_1RE0RA_0RC0LF_0LB1LF_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_03 : ~halts (TM_from_str "1RB---_0RC1RF_1LC0LD_1LE0LC_1RB0RG_0LG1RE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RC0RD_1RE0RC_1LB0LG_0RG1LE_1RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RC_1LD1LE_1LF0RC_0LG0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LC_1RD1RE_1RF0LC_0RG0RA_0RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RG1RD_1RC0LE_0RC1LF_0LG0LB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LG1LD_1LC0RE_0LC1RF_0RG0RB_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_06 : ~halts (TM_from_str "1RB---_1LC0RG_0LF0LD_1LE0LB_1RF1RC_1LD0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF0RD_1RE0RB_1LF1LC_1RD0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_07 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_0RB1RD_0RC1LF_1LB0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_0LB1LD_0LC1RF_1RB0RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LE1LD_1LC0LG_1RA0RF_1RD0LD_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RE1RD_1RC0RG_1LA0LF_1LD0RD_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6453_09 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LB0RG_0LB1LF_0RG1LC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RB0LG_0RB1RF_0LG1RC_0RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD---_0RE0RB_0RF1LC_1LG0LA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD---_0LE0LB_0LF1RC_1RG0RA_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_11 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RC_1LF1LE_0LG1LA_0LD0RB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LC_1RF1RE_0RG1RA_0RD0LB_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_12 : ~halts (TM_from_str "1RB---_1RC1RE_0LC1LD_0LE0RB_0RB1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RC1RD_0RE0LB_0LB1RF_0RG0RA_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG0LD_1LA0RD_0RF---_0RB0RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RG0RD_1RA0LD_0LF---_0LB0LG_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RD_1LE0RD_1LF1RC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0LD_1RE0LD_1RF1LC_0RE0RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_15 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD1LC_0RE0LD_1RF1RF_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD1RC_0LE0RD_1LF1LF_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_16 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0RB_1LE---_0LE1RA_1RB0LG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0LD0LB_1RE---_0RE1LA_1LB0RG_1LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_17 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LC_0RB1LF_1RF0LG_1RC0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RC_0LB1RF_1LF0RG_1LC0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6453_18 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LB_0LE1LC_0RF0LG_1RF0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RB_0RE1RC_0LF0RG_1LF0LE_1RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_19 : ~halts (TM_from_str "1RB0LD_0RC0LG_0RD1RG_0RE0RB_1LF---_0LF1RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_0LD1LG_0LE0LB_1RF---_0RF1LA_1RB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_20 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD1RF_1LA0LB_0LG0RF_0LG1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD1LF_1RA0RB_0RG0LF_0RG1LC_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_21 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB1LE_1LA1LG_0LA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RB1RE_1RA1RG_0RA0LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF0LE_1RE1RB_0RF1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF0RE_1LE1LB_0LF1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RB_1RB0LE_1LF1RB_---0LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD0LB_1LB0RE_1RF1LB_---0RG_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6453_24 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0LG_1LE1RF_0LE1RD_0RB---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0LD0RG_1RE1LF_0RE1LD_0LB---_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
