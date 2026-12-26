(* CTL7D_1992.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1992) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0LA1LF_1RF1LG_1LD0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LE_0RA1RF_1LF1RG_1RD0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LA_1LC1LC_1LA0LF_1LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1RA_1RC1RC_1RA0RF_1RG---_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1992_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RF_1LC1RB_1RD0LC_0RG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1LF_1RC1LB_1LD0RC_0LG0RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA1RF_0LF1LC_0LB0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD---_1RA1LF_0RF1RC_0RB0LG_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1992_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RE_1RA1LA_0LD1RE_1LC0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LE_1LA1RA_0RD1LE_1RC0LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD---_1LA1LD_0LD0RF_0RA1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD---_1RA1RD_0RD0LF_0LA1LG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA---_0LB1RE_1LG0LD_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LF_0RA---_0RB1LE_1RG0RD_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LF_1LA1LC_1LD1LG_0RD---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RF_1RA1RC_1RD1RG_0LD---_0LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1992_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_0RE1RF_0LF0LC_1LA0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_0LE1LF_0RF0RC_1RA0LB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_09 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RG_0LB0LG_0RG0LF_1LA---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LG_0RB0RG_0LG0RF_1RA---_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_10 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LB_1RF0LG_1LD1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LE_0RA1RB_1LF0RG_1RD1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_11 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_0RF1LC_1LA1LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_0LF1RC_1RA1RB_0RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0LD_1LA0RD_1LC0LF_0LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD0RD_1RA0LD_1RC0RF_0RG0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RG_1LA0LA_1LD0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA0LG_1RA0RA_1RD0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD---_1LE0RB_0LF1LD_0LA0RD_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD---_1RE0LB_0RF1RD_0RA0LD_0LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_15 : ~halts (TM_from_str "1RB0LE_1LB1RC_---0RD_1LE1RB_0RF1LG_1LG1LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_---0LD_1RE1LB_0LF1RG_1RG1RD_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_16 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LD0RC_0LE1LD_1RF0LF_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1RD0LC_0RE1RD_1LF0RF_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_17 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_18 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1RC0RC_1RF---_0LG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0LC_1LC0LC_1LF---_0RG1RG_0RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_19 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LA_1RB1RE_1RF0LC_0LC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RA_1LB1LE_1LF0RC_0RC0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1992_20 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RG0RD_0RG1RE_1LF---_0LB1LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LG0LD_0LG1LE_1RF---_0RB1RG_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_21 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD1LB_0RE1RA_1RF1RD_0LD---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD1RB_0LE1LA_1LF1LD_0RD---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_22 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RD1LB_0RF0RA_1RD---_1RA1RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LD1RB_0LF0LA_1LD---_1LA1LD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_23 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_0RB1RA_1RF1LE_1RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RC1RA_0LB1LA_1LF1RE_1LG0RF_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1992_24 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RC0LD_1LA1LE_0RF1LC_---1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LC0RD_1RA1RE_0LF1RC_---1LG_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
