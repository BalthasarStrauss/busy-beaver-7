(* CTL7D_4073.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4073) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RA1LD_1LE0LA_1LB0LF_0RG1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LA1RD_1RE0RA_1RB0RF_0LG1LB_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RA_0LE1LD_1RF0LF_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LA_0RE1RD_1LF0RF_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_02 : ~halts (TM_from_str "1RB0LC_1LC1RG_0LD1LD_1RE1LC_0RF0LD_1RA0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_0RD1RD_1LE1RC_0LF0RD_1LA0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4073_04 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RE_1LF1LE_1LG0RA_1LA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD0LE_1RF1RE_1RG0LA_1RA1LA_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LC_1RA1LD_1RF0LD_---1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RC_1LA1RD_1LF0RD_---1LG_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4073_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1RD1RE_1LE---_1LA0LF_1RA1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1LD1LE_1RE---_1RA0RF_1LA1RF_0LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_07 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RE_1LB1LD_1RA0LA_1LG1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD0LE_1RB1RD_1LA0RA_1RG1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_08 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA1LD_0LE0RB_1LC0LF_0LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RA1RD_0RE0LB_1RC0RF_0RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0LC0RA_1RF0RE_1RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0RC0LA_1LF0LE_1LA0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1LC_1RE1LD_0RF1RE_0LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1RC_1LE1RD_0LF1LE_0RG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_11 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1LD_1RE0LA_0RB0RF_1RE0RG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LG1RD_1LE0RA_0LB0LF_1LE0LG_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_12 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RE0LD_1LA0LE_1LD0LF_1RG---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_0LE0RD_1RA0RE_1RD0RF_1LG---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_13 : ~halts (TM_from_str "1RB0LD_0LC0RC_1RA0RD_1LE0LF_1LC0LC_1RD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LC_1LA0LD_1RE0RF_1RC0RC_1LD1RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LC1RD_0LE0LA_1LA1RF_0RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RC1LD_0RE0RA_1RA1LF_0LG1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_15 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_1RG0RF_---1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_1LG0LF_---1LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_16 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD1RC_1LE1LF_0LA0RA_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD1LC_1RE1RF_0RA0LA_1LG1RB_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_17 : ~halts (TM_from_str "1RB0LD_0RC0RD_0RD1LE_1LB1RA_0LF---_1LG0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_0LD1RE_1RB1LA_0RF---_1RG0RA_1LE0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_18 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LB1RD_1RE1LG_1LF1LB_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RB1LD_1LE1RG_1RF1RB_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_19 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0RG_0RF0RG_0LA1LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0LG_0LF0LG_0RA1RA_0RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_20 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LF_1LA0LA_1RB0LA_1LF0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0RF_1RA0RA_1LB0RA_1RF0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_21 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RG_1LA0LA_1RB1RF_0LD1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LG_1RA0RA_1LB1LF_0RD1RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_22 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_1RF0LA_0RG1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_1LF0RA_0LG1RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4073_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_1RF0LA_1RG1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_1LF0RA_1LG1RC_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4073_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0RF_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0LF_0RG0RD_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
