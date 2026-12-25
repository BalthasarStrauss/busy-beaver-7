(* CTL7D_749.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 749) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD0RB_0LF0LE_1LC1LF_1RE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD0LB_0RF0RE_1RC1RF_1LE0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD0RD_0LF1RE_1LF0LF_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD0LD_0RF1LE_1RF0RF_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_749_02 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0RA_0RE0LG_1LF1RB_1LC---_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD0LA_0LE0RG_1RF1LB_1RC---_1RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0RA_1LE0LF_0LF1LE_1LA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD0LA_1RE0RF_0RF1RE_1RA0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD1LC_1LB1LE_1RA0LE_1LE0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD1RC_1RB1RE_1LA0RE_1RE0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LA0LE_0RC1LF_1RA0LC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RA0RE_0LC1RF_1LA0RC_0RE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_06 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LA0LE_0RC1LF_1RA0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RA0RE_0LC1RF_1LA0RC_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LA0LE_0RC1LF_1RA0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RA0RE_0LC1RF_1LA0RG_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LA0LE_0RG1LF_1RA0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RA0RE_0LG1RF_1LA0RC_1RD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1LG1LE_1LF0LE_1RA1LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD---_1RG1RE_1RF0RE_1LA1RG_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LF_1LE1LD_1RA0LE_1LE0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RF_1RE1RD_1LA0RE_1RE0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LF_1LE1LD_1RA0LE_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RF_1RE1RD_1LA0RE_1RG0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LE_1RF0LE_1LF0LC_1RA1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1RE_1LF0RE_1RF0RC_1LA1LD_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_0RE0LD_1LC1LB_1RE1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_0LE0RD_1RC1RB_1LE1LA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RB_1LE0LD_1LF0LE_1RA1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LB_1RE0RD_1RF0RE_1LA1RF_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_15 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RC_1RE0LD_1LF0LB_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LC_1LE0RD_1RF0RB_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RF_1LE0LD_1LF0LE_1RA1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LF_1RE0RD_1RF0RE_1LA1RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_17 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0RE_1LE0LD_1RA0LD_1RC---_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0LE_1RE0RD_1LA0RD_1LC---_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_18 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1RA_1LE1LE_1LF0LD_1RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD1LA_1RE1RE_1RF0RD_1LA0RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_19 : ~halts (TM_from_str "1RB0RF_1RC1LA_1LD0RA_0LB0LE_0RB0LD_---0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RA_1RD0LA_0RB0RE_0LB0RD_---0LG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_20 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RD_1RF0LE_1RB0LB_1LG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LD_1LF0RE_1LB0RB_1RG1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_21 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD0RA_1LE---_1LB0LF_0LG0LE_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD0LA_1RE---_1RB0RF_0RG0RE_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_22 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LC_1RE0RA_1LA---_0LF1LG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RC_1LE0LA_1RA---_0RF1RG_0RB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_23 : ~halts (TM_from_str "1RB0RF_1RC1LB_1RD1LC_1RE0RA_1LA---_0LF1LG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1LD1RC_1LE0LA_1RA---_0RF1RG_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_749_24 : ~halts (TM_from_str "1RB0RF_1RC1LC_0RD0LE_1LA1RD_0RG0LF_1LE0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_0LD0RE_1RA1LD_0LG0RF_1RE0RB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
