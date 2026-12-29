(* CTL7D_010.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 10) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_1LG1LE_1RF1LF_0LC0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LA_1RG1RE_1LF1RF_0RC0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_01 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_02 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_03 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_04 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_06 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LA_1RB1LF_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0RA_1LB1RF_1RE0RG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_07 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LE_1RB1LF_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0RE_1LB1RF_1RE0RG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_08 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LG_1RB1LF_1LE0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0RG_1LB1RF_1RE0RD_0LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_09 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LG_1RB1LF_1LE0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0RG_1LB1RF_1RE0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_10 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0RB_1RB1LF_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0LB_1LB1RF_1RE0RG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_11 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0RG_1RB1LF_1LE0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0LG_1LB1RF_1RE0RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_12 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0RG_1RB1LF_1LE0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LA_0RE0LG_1LB1RF_1RE0RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_010_13 : ~halts (TM_from_str "1RB1RC_1LC0RB_1RF1LD_1LE0LE_1RB0LG_---0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1LF1RD_1RE0RE_1LB0RG_---0LA_0RD1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_14 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RF_1LE1LD_0LA0LD_1RG1LB_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LF_1RE1RD_0RA0RD_1LG1RB_0LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_15 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_1LE0LF_1RC1RE_0RE0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LG_1RE0RF_1LC1LE_0LE0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_16 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_1LE0LF_1RC1RE_0RG0LD_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LG_1RE0RF_1LC1LE_0LG0RD_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_17 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RB_1LE0RA_1LB1LF_0LD0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD0LB_1RE0LA_1RB1RF_0RD0RG_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_18 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RB_1LE0RA_1LB1LF_0LD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD0LB_1RE0LA_1RB1RF_0RD0RG_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_19 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RB_1LE0RA_1LB1LF_0LD0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD0LB_1RE0LA_1RB1RF_0RD0RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_20 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RB_1LE0RA_1LB1LF_0LD1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RD0LB_1RE0LA_1RB1RF_0RD1RG_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_21 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_0LB1LD_1RF---_0RC1RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_0RB1RD_1LF---_0LC1LG_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_22 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_0LB1LD_1RF---_0RC1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_0RB1RD_1LF---_0LC1LG_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_23 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_0LB1LD_1RF---_0RC1RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_0RB1RD_1LF---_0LC1LG_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_010_24 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_0LB1LD_1RF---_0RC1RG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_0RB1RD_1LF---_0LC1LG_0LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
