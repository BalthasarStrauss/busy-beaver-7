(* CTL7D_1085.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1085) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE1LD_1LA1LG_0RB0LF_1RG---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0LE1RD_1RA1RG_0LB0RF_1LG---_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RF1LD_1RE0LC_1RF0LE_1RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0LF1RD_1LE0RC_1LF0RE_1LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1085_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RA1LD_1RB1LG_---1RF_0RB0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0LA1RD_1LB1RG_---1LF_0LB0LD_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RG0RA_1LE1RB_1LA1LE_---1RC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0LG0LA_1RE1LB_1RA1RE_---1LC_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LD1LC_1RE0LB_0RA1LE_1RG0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RD1RC_1LE0RB_0LA1RE_1LG0RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE0LF_1LF1LE_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE0RF_1RF1RE_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_06 : ~halts (TM_from_str "1RB0LD_1LC1LA_---1RB_0LE1LB_1RF1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RA_---1LB_0RE1RB_1LF1RE_0LG1LF_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_07 : ~halts (TM_from_str "1RB0LD_1LC1LB_1LE0LD_1LE0LG_1RF1LE_1LB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1RE0RD_1RE0RG_1LF1RE_1RB0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_0LE0LA_1RE0RB_1RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_0RE0RA_1LE0LB_1LA0LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_0LE0LA_1RE0RB_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0RC_0RE0RA_1LE0LB_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RF_1RA1LE_0LA0LG_0RE---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LF_1LA1RE_0RA0RG_0LE---_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_11 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RG_---0LE_1LF1LE_0LA1RA_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LG_---0RE_1RF1RE_0RA1LA_0LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1LC_1RF1LE_1LB1RA_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1RC_1LF1RE_1RB1LA_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_13 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0RB_1LB1LE_0LE1LF_1LG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD0LB_1RB1RE_0RE1RF_1RG---_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RG_1LA0LE_1RF0RE_0LF1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LG_1RA0RE_1LF0LE_0RF1RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_1LF1LE_1LC---_1LG0LC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_1RF1RE_1RC---_1RG0RC_0RA1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RD_1LA1LE_0LF0RC_1LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LD_1RA1RE_0RF0LC_1RG0LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1RC1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1LC1LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_0RC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_0LC0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF1RC_1RG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF1LC_1LG0LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_1RF1RC_1RG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_1LF1LC_1LG0RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_1LB1LD_0LG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_1RB1RD_0RG0LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_22 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD1RF_1RE0LA_1LD0RD_0RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD1LF_1LE0RA_1RD0LD_0LG---_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1085_23 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_0LC0LB_0RA---_0RD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_0RC0RB_0LA---_0LD1LG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1085_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LE_1RA1LD_1LA---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LF_0RG0RE_1LA1RD_1RA---_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
