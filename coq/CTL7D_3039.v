(* CTL7D_3039.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3039) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_00 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_01 : ~halts (TM_from_str "1RB0LF_1LC---_1LG1LD_0RE1LA_1LC1RD_1RD0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RG1RD_0LE1RA_1RC1LD_1LD0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_02 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RA0LA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LA0RA_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_03 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_1RB1RE_1LF1RC_1LG1LF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_1LB1LE_1RF1LC_1RG1RF_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_04 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RA0RD_---1RE_1LF1RC_1LG1RG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LA0LD_---1LE_1RF1LC_1RG1LG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE0LF_1LF1RE_1LA1LG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_1RE0RF_1RF1LE_1RA1RG_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3039_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1RB_0RA1LE_0LA0LG_0LD1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1LB_0LA1RE_0RA0RG_0RD1RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RG_1RA---_1LC0LA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LG_1LA---_1RC0RA_1LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LE1LD_1LA---_0RC0RF_0LA1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RE1RD_1RA---_0LC0LF_0RA1RG_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_1LE1LF_0RD0RG_1LA0LB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---1RD_1RE1RF_0LD0LG_1RA0RB_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_10 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LD0LC_0RE1RG_1RA1RF_1LC1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_0RD0RC_0LE1LG_1LA1LF_1RC1LD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_11 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_0LB1LF_0RE0LA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_0RB1RF_0LE0RA_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_12 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LB---_1RA1LF_1RF1LG_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LB_1RB---_1LA1RF_1LF1RG_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_13 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1RA_0RE---_1LE0LF_1RB0LB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD1LA_0LE---_1RE0RF_1LB0RB_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE0RG_1LA1RG_1LA1LD_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE0LG_1RA1LG_1RA1RD_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RE_0LE1RA_1LA---_0LG1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LE_0RE1LA_1RA---_0RG1RG_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1LE1LD_1LA1LG_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LB_1RE1RD_1RA1RG_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_17 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LA1LC_1LB0RC_1LG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_0RA1RC_1RB0LC_1RG---_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1RE0LE_1LF1RG_1LA0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1LE0RE_1RF1LG_1RA0RA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RF_1RE0RF_1LF0RG_1LA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LF_1LE0LF_1RF0LG_1RA0RA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_20 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RE_1RE0LE_1RA1LD_0LG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LE_1LE0RE_1LA1RD_0RG1RF_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LC0RB_0RC1LE_0LF---_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RC0LB_0LC1RE_0RF---_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RG_1LA0LD_0RF---_0LB0RA_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LG_1RA0RD_0LF---_0RB0LA_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_23 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LD_1LE1LC_1RA1LG_1RA1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RD_1RE1RC_1LA1RG_1LA1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3039_24 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD1RE_1LA0LD_1RB0RB_---0LG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD1LE_1RA0RD_1LB0LB_---0RG_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
