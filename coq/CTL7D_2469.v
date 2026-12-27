(* CTL7D_2469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2469_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1LA0LC_0LD0RG_0RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RE_1RA0RC_0RD0LG_0LB0LA_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LF_1RC1LE_0LA0LD_1RB1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RF_1LC1RE_0RA0RD_1LB1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LF_1RC1LE_0LA0LD_1RB1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RF_1LC1RE_0RA0RD_1LB1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0LE_1LA1LD_---0RF_1RG0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0RE_1RA1RD_---0LF_1LG0RA_1RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LB_1RE1LB_0LF0RB_---1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RB_1LE1RB_0RF0LB_---1RG_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_05 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_0RC0LE_1LA1LF_0LD1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_0LC0RE_1RA1RF_0RD1RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD---_1LE1RA_0RF0LE_1LA0RC_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD---_1RE1LA_0LF0RE_1RA0LC_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_07 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1RF---_1RA0RD_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1LF---_1LA0LD_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_08 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD0LG_1LE1LB_1RA1LC_1LD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_0RD0RG_1RE1RB_1LA1RC_1RD0RF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_09 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0RF_1LE0RG_1RD0LF_1RA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0LF_1RE0LG_1LD0RF_1LA0RE_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE0RD_0LC1LA_1RD1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE0LD_0RC1RA_1LD1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_0LE1LG_0LC1LC_1LA1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF1RD_0RE1RG_0RC1RC_1RA1RE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA1LD_0LE---_0LF1LG_0LC1RF_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA1RD_0RE---_0RF1RG_0RC1LF_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_0LE0LA_0RF0LF_1LG---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_0RE0RA_0LF0RF_1RG---_1RC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RA1LD_0RE1LC_0LC0LF_0LE---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1LA1RD_0LE1RC_0RC0RF_0RE---_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_15 : ~halts (TM_from_str "1RB0RB_0LC0LF_0RE0RD_1RC0RG_1LE1LF_1LA1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_0LE0LD_1LC0LG_1RE1RF_1RA1LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_16 : ~halts (TM_from_str "1RB0RB_1LA1LC_0RD1LE_0RB1RD_0LA1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0LD1RE_0LB1LD_0RA1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_17 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD0LF_1RE1LD_0LA0RD_---0LG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB0RC_1RD0RF_1LE1RD_0RA0LD_---0RG_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_18 : ~halts (TM_from_str "1RB0RB_1LC0LF_0RD1LB_1RG1RE_0RC0LF_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0LD1RB_1LG1LE_0LC0RF_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_19 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RE0LD_0LC0LG_1RA0RC_---0LA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1LE0RD_0RC0RG_1LA0LC_---0RA_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_20 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LF0LD_1RE0LG_0RA0RG_0LC---_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RF0RD_1LE0RG_0LA0LG_0RC---_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_21 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RD0LB_0RF0RE_1RD1RF_1RA---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LD0RB_0LF0LE_1LD1LF_1LA---_1RA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_22 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RE0LD_0LC0LF_1RA0RC_1RG1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1LE0RD_0RC0RF_1LA0LC_1LG1RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2469_23 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0RF0LG_1RF1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0LF0RG_1LF1RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2469_24 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LC0LD_1RE0LF_0RA1RG_0LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RC0RD_1LE0RF_0LA1LG_0RA0LG_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
