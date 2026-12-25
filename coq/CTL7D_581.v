(* CTL7D_581.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 581) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_00 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1LC_1RE0LE_1RF1LG_1LC0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RD1RC_1LE0RE_1LF1RG_1RC0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_01 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1LC_1RE0LE_1RF1LG_1LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RD1RC_1LE0RE_1LF1RG_1RC0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_02 : ~halts (TM_from_str "1RB0RD_0LC---_0LF1LD_1RE1LC_1RG1LA_1RE0LE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RF1RD_1LE1RC_1LG1RA_1LE0RE_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_03 : ~halts (TM_from_str "1RB0RD_0LC---_1LF0RD_1RE1RA_0RC1RG_1LE1LC_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1RF0LD_1LE1LA_0LC1LG_1RE1RC_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_04 : ~halts (TM_from_str "1RB0RD_0LC---_1RC1LD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LC1RD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_05 : ~halts (TM_from_str "1RB0RD_0LC---_1RC1LD_1RE0LA_0RF0RE_1LC0LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LC1RD_1LE0RA_0LF0LE_1RC0RG_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_06 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_0LG0RE_1RF1LG_0RC0RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LD1RC_0RG0LE_1LF1RG_0LC0LA_0RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_07 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_08 : ~halts (TM_from_str "1RB0RD_0LC---_1RE0LD_1RC1LF_1RA0RC_0LG1LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LE0RD_1LC1RF_1LA0LC_0RG1RC_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_09 : ~halts (TM_from_str "1RB0RD_0LC0LA_0RE0LD_1LE1LB_1RF0LG_1RA0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_0LE0RD_1RE1RB_1LF0RG_1LA0LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_10 : ~halts (TM_from_str "1RB0RD_0LC0LA_0RE0LD_1LE1LB_1RF1LG_1RA0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_0LE0RD_1RE1RB_1LF1RG_1LA0LB_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_581_11 : ~halts (TM_from_str "1RB0RD_0LC0LB_0RG0RD_1RE0LE_1LF0RD_---1LA_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RB_0LG0LD_1LE0RE_1RF0LD_---1RA_1LG1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_12 : ~halts (TM_from_str "1RB0RD_0LC0LE_0RF0LD_1LE1RC_1LB0LG_1RD1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RE_0LF0RD_1RE1LC_1RB0RG_1LD1RB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_13 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RD1LD_1LE0RA_1LF1LB_0LG---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RE_1LD1RD_1RE0LA_1RF1RB_0RG---_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_14 : ~halts (TM_from_str "1RB0RD_0LC0LF_1LD1LC_1RE0LB_0LC0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_1RD1RC_1LE0RB_0RC0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_15 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RC1RD_1LE1RG_---1LF_1RA0LB_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_1LC1LD_1RE1LG_---1RF_1LA0RB_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_16 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RD1LC_1RG1RE_1LB1RD_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_1LD1RC_1LG1LE_1RB1LD_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_17 : ~halts (TM_from_str "1RB0RD_0LC0LG_---1LD_1RA0LE_1LF0LA_1RE1RC_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_---1RD_1LA0RE_1RF0RA_1LE1LC_0LF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_18 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LD1LC_0RE0LF_1RA1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_0RD1RC_0LE0RF_1LA1LF_1LG0RD_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_19 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LD1LC_0RE0LF_1RA1RG_1RE0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_0RD1RC_0LE0RF_1LA1LG_1LE0RD_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_20 : ~halts (TM_from_str "1RB0RD_0LC0RC_1LE1RD_1LE---_0RG0LF_1LB0LA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LC_1RE1LD_1RE---_0LG0RF_1RB0RA_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_21 : ~halts (TM_from_str "1RB0RD_0LC0RC_1RG1RD_1LE---_0RG0LF_1LB0LA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LC_1LG1LD_1RE---_0LG0RF_1RB0RA_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_22 : ~halts (TM_from_str "1RB0RD_0LC0RF_---1LD_1RE0LE_1RG1LB_0LD1LF_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_---1RD_1LE0RE_1LG1RB_0RD1RF_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_23 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD1LC_1RE0LD_1RA0LA_0RG0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD1RC_1LE0RD_1LA0RA_0LG0RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_581_24 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD1LC_1RE0LD_1RA0LA_1RG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD1RC_1LE0RD_1LA0RA_1LG0RC_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
