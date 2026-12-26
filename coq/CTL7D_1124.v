(* CTL7D_1124.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1124) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1124_00 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RF1RD_1RE0RD_1LA0LE_1RB0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1LF1LD_1LE0LD_1RA0RE_1LB0LG_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_01 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RG0RD_1RA0LE_1RF0LD_0LB---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1LG0LD_1LA0RE_1LF0RD_0RB---_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_02 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RG0RD_1RA0LE_1RF0LD_1RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1LG0LD_1LA0RE_1LF0RD_1LG---_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1124_03 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RG1LD_0LE0RG_0LF---_1RA0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1LG1RD_0RE0LG_0RF---_1LA0RF_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LG1LA_0RF1RA_1RF0LC_---1RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RG1RA_0LF1LA_1LF0RC_---1LA_1LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RB1RC_1LA1RA_0LF0LG_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LB1LC_1RA1LA_0RF0RG_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RB1RC_1LA1RA_1LF0LG_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LB1LC_1RA1LA_1RF0RG_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RF0LD_1RE0LC_0RB0RG_0LB0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LF0RD_1LE0RC_0LB0LG_0RB0RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RF0RB_1LA1RC_1LC0LG_---1LD_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LF0LB_1RA1LC_1RC0RG_---1RD_1RE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0RD_1RC1LD_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0LD_1LC1RD_1RF0RG_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RA0LD_0RC0RG_---0LF_1RD0LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LA0RD_0LC0LG_---0RF_1LD0RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RA1LD_1RE0LF_---0RC_1LD0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LA1RD_1LE0RF_---0LC_1RD0RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD1LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_16 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RF_1RE0LA_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LF_1LE0RA_0LD1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_17 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RC0LB_0RA1RG_1LF---_1LG0LA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LC0RB_0LA1LG_1RF---_1RG0RA_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1124_18 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RD1LA_1RG1RB_1RF1LF_0LC0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LD1RA_1LG1LB_1LF1RF_0RC0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RF0LD_1RE0LC_0RB0RG_0LF1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1LF0RD_1LE0RC_0LB0LG_0RF1RC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_20 : ~halts (TM_from_str "1RB1LE_1LC1RE_---1LD_1RA1LF_1RG0RD_0LD0LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_---1RD_1LA1RF_1LG0LD_0RD0RC_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_21 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LA0LD_1LC1LD_0RG1RF_0RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RA0RD_1RC1RD_0LG1LF_0LA1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_22 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LC0LD_1RE1LD_0RF1LC_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RC0RD_1LE1RD_0LF1RC_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_23 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LE0LD_0RB---_1RF0LG_0RF0RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RE0RD_0LB---_1LF0RG_0LF0LA_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1124_24 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LF0LD_1RE1LD_0RF1LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1RF0RD_1LE1RD_0LF1RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
