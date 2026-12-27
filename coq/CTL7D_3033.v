(* CTL7D_3033.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3033) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_00 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RA1LD_1RE1LF_---0RC_0LG1RC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1LA1RD_1LE1RF_---0LC_0RG1LC_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD0LB_1RE0RG_0RF0RA_0LF0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD0RB_1LE0LG_0LF0LA_0RF0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG1LA_0LC0RE_1LF0RG_0RC---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RG1RA_0RC0LE_1RF0LG_0LC---_0RA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF1LD_0RE0LA_---0LB_1RB1RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF1RD_0LE0RA_---0RB_1LB1LG_1LB1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0LC_1RD1LA_0RF---_1LB1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RD0RC_1LD1RA_0LF---_1RB1LG_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_05 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD---_1LE1RE_0LF0RG_0LA1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD---_1RE1LE_0RF0LG_0RA1RD_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_0RE1RD_1LF0RG_0LB0RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_0LE1LD_1RF0LG_0RB0LB_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_07 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD---_1LA1RE_0RA0LF_0LG1LE_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD---_1RA1LE_0LA0RF_0RG1RE_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3033_08 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RB_1LE1LF_0LE0LA_0LF1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0LB_1RE1RF_0RE0RA_0RF1RE_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_09 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LF_1RE1LD_1LF0RD_0RC1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RF_1LE1RD_1RF0LD_0LC1RG_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0RG_1LB1LE_0LF0RF_1RG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1LD0LG_1RB1RE_0RF0LF_1LG0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_11 : ~halts (TM_from_str "1RB0LC_0LC0LB_1LG1LD_1RE1LA_0RF1RF_0RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_1RG1RD_1LE1RA_0LF1LF_0LC0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_12 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1LC_1RE0LD_0RB0RF_---0LD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD1RC_1LE0RD_0LB0LF_---0RD_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_13 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF1RD_1LG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF1LD_1RG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_14 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RB_1LE1LC_1RF0RA_---1RD_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0LB_1RE1RC_1LF0LA_---1LD_1RE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_15 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0RD_1LE0RA_1LG0LF_0LB1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA0LD_1RE0LA_1RG0RF_0RB1RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_16 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD0RA_1RE1LC_0RF---_1LA1RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD0LA_1LE1RC_0LF---_1RA1LE_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_17 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RB0LA_1LC1RE_0RD1RF_0RG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0LB0RA_1RC1LE_0LD1LF_0LG---_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LB_1LA0LF_1LF0RA_1LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RB_1RA0RF_1RF0LA_1RG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_19 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0LA_0RD1LE_1LF---_1LA0RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0RA_0LD1RE_1RF---_1RA0LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_20 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LG_1RE1RF_1RB1LB_0RA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RG_1LE1LF_1LB1RB_0LA---_1LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_21 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1LC_0LE0RE_0RF0LG_---0RB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB1RC_0RE0LE_0LF0RG_---0LB_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_22 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB---_0RF0LB_1RG1RB_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB---_0LF0RB_1LG1LB_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_23 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LG_1RE1LD_1LF0RD_0LD1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RG_1LE1RD_1RF0LD_0RD1RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3033_24 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD0LD_1RE0LE_1LA1RF_0RG---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD0RD_1LE0RE_1RA1LF_0LG---_1RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
