(* CTL7D_1664.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1664) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LC---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RC---_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD0RB_1LD1LE_0LA0LF_1LC---_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD0LB_1RD1RE_0RA0RF_1RC---_0LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_02 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RA_0LE---_1LF1LC_0LA1LA_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LA_0RE---_1RF1RC_0RA1RA_0RE1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_03 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0LA_1LE0RF_0LA0LD_1LD0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD0RA_1RE0LF_0RA0RD_1RD0LB_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_04 : ~halts (TM_from_str "1RB1LG_0RC1RE_0LD1RB_1LE---_1RC0LF_1LG1LA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0RD1LB_1RE---_1LC0RF_1RG1RA_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_05 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1LA_0LC---_0RF0RC_1RC0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1RA_0RC---_0LF0LC_1LC0LG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_06 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD0RA_0LE0LC_1RG0LF_1RG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LG_1RD0LA_0RE0RC_1LG0RF_1LG---_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF0LD_0RA0LG_0RC0RB_0LA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF0RD_0LA0RG_0LC0LB_0RA0LB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LA1RD_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RA1LD_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LA1RD_1RD0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RA1LD_1LD0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_1LA0RF_1RF1RB_0RB0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_1RA0LF_1LF1LB_0LB0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RC0LD_1LE---_1LA0LG_1RB0RA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LC0RD_1RE---_1RA0RG_1LB0LA_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LE1LD_1LA0LF_0RC0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LE0RD_1RE1RD_1RA0RF_0LC0LA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_13 : ~halts (TM_from_str "1RB1LG_1LC1RC_0RF1LD_0RE0LE_0LA1LA_---1RB_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_0LF1RD_0LE0RE_0RA1RA_---1LB_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_14 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RE_1LE1RE_1LF0RF_0LB0LA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LE_1RE1LE_1RF0LF_0RB0RA_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_15 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RA_0LE0LD_1RF1LE_0RB1RF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LA_0RE0RD_1LF1RE_0LB1LF_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_16 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LE_0RE1RF_0RF0LG_1LG1RC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RE_0LE1LF_0LF0RG_1RG1LC_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_17 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD0RD_1RE0LE_1LF0RE_0LA1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1LD0LD_1LE0RE_1RF0LE_0RA1RB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_18 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LE_1RA0LC_0RD1LF_1LF1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RE_1LA0RC_0LD1RF_1RF1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1664_19 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RA_1LE0LD_1LF0LF_0LA1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LA_1RE0RD_1RF0RF_0RA1RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_20 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD1RG_1LE0RC_---1LF_0LA0LA_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD1LG_1RE0LC_---1RF_0RA0RA_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_21 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0LE_1RA0LE_1RA0LF_0LC0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0RE_1LA0RE_1LA0RF_0RC0RB_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_22 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1RB_1LB0LE_0RF1LF_0LA1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1LB_1RB0RE_0LF1RF_0RA1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_23 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LC_1LF1LE_0LF1LD_0RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RC_1RF1RE_0RF1RD_0LB1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1664_24 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LC_1LF1LE_1RC1LD_0RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0RC_1RF1RE_1LC1RD_0LB1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
