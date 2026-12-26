(* CTL7D_2124.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2124) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1LD_1LE0RE_1LF0LE_1RA0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD1RD_1RE0LE_1RF0RE_1LA0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2124_01 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RA_0LG0LE_0RF1LC_1RD---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LA_0RG0RE_0LF1RC_1LD---_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_02 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LD1LC_0RE0LB_1LF1RE_---1RA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RG_1RD1RC_0LE0RB_1RF1LE_---1LA_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2124_03 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA1LC_1RA1RE_0LF1RE_---0LA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1RA1RC_1LA1LE_0RF1LE_---0RA_1LD0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_04 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LE_0LE1LD_1RG0LF_0RC0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RE_0RE1RD_1LG0RF_0LC0RC_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2124_05 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1RA0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1LA0LD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_06 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LA_0LE---_0LF1LE_0RA1LD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0RA_0RE---_0RF1RE_0LA1RD_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_07 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RG_1LE0LD_0RG0RF_---0LC_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LG_1RE0RD_0LG0LF_---0RC_1LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_08 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LA_0RD0LE_1LF1LC_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RA_0LD0RE_1RF1RC_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_09 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_10 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_11 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1RF_1LB1LA_1LD0LE_---1RE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD1LF_1RB1RA_1RD0RE_---1LE_1LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_12 : ~halts (TM_from_str "1RB0RG_1LC---_0LA1RD_0RG1LE_0RB0LF_1RD0LD_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RA1LD_0LG1RE_0LB0RF_1LD0RD_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_13 : ~halts (TM_from_str "1RB0RG_1LC---_0RA0LD_1RE0LA_0RF0LC_1RG1RE_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LA0RD_1LE0RA_0LF0RC_1LG1LE_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_14 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_1RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_15 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LD0LB_0RE0LC_1RF---_1RA0RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0RD0RB_0LE0RC_1LF---_1LA0LF_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_16 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD0LB_1RE1LD_1RF0LB_1RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD0RB_1LE1RD_1LF0RB_1LA0LF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_17 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1LC_0LG0RE_0RA1LF_0LC---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1RC_0RG0LE_0LA1RF_0RC---_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_18 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LF1LD_0RE0LA_---0LB_1RA1LC_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RF1RD_0LE0RA_---0RB_1LA1RC_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_1RE0RG_0RF0LE_1LA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_1LE0LG_0LF0RE_1RA---_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LF_0RC0LF_1RD0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RF0RD_1LA0RF_0LC0RF_1LD0RD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LB_0RE1LB_1RF0LD_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RB_0LE1RB_1LF0RD_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_0LB0LC_1RF1LE_0RB1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_0RB0RC_1LF1RE_0LB1LF_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LD_0LF0RA_1RA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RD_0RF0LA_1LA---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2124_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RF1LD_0LE1LG_1LC0LE_---0RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LF1RD_0RE1RG_1RC0RE_---0LB_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
