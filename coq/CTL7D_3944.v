(* CTL7D_3944.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3944) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_00 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1LD_0RE1LG_1LA1RD_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RB1RD_0LE1RG_1RA1LD_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1LF_0LA1RA_1LA---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1RF_0RA1LA_1RA---_1LB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RB_1RE0LA_1LD0RF_1RG---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA1LB_1LE0RA_1RD0LF_1LG---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LF0RG_0LG0RG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RF0LG_0RG0LG_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LF0RG_0RB1LF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RF0LG_0LB1RF_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RE_0LE0LD_0RG1RF_0LG---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LE_0RE0RD_0LG1LF_0RG---_1LA1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LF_1LA0LA_1LC0RG_---1RE_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1RF_1RA0RA_1RC0LG_---1LE_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_07 : ~halts (TM_from_str "1RB0LD_0RC1RG_0LD---_1LE1LD_1RF0LE_1RF0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_0RD---_1RE1RD_1LF0RE_1LF0LG_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_08 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1LF_1RE0LA_1LD1RA_0RD---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1RF_1LE0RA_1RD1LA_0LD---_0LD0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_09 : ~halts (TM_from_str "1RB0LD_1LC---_0RE0RA_1LE1LC_1LF0LA_1RG0RC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE0LA_1RE1RC_1RF0RA_1LG0LC_1RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_10 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LG0LD_1RE0LE_0RB1LA_0RG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1RG0RD_1LE0RE_0LB1RA_0LG---_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_11 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RE1LA_1RC1LD_1LA0RF_1RG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LE1RA_1LC1RD_1RA0LF_1LG1RA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0LD_1RA1LG_1LC0RA_1RE1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF0RD_1LA1RG_1RC0LA_1LE1RB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_1LE---_1RB0LG_0RC1RB_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_1RE---_1LB0RG_0LC1LB_0RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA1RC_0LG0LE_1LF0LE_1LD---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA1LC_0RG0RE_1RF0RE_1RD---_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3944_15 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RA_---1LC_1RA0RF_0RG0RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1RA1LA_---1RC_1LA0LF_0LG0LE_1RB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_16 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD1LC_1RE1LD_0RA0LF_0RA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD1RC_1LE1RD_0LA0RF_0LA1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_17 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LA_0LF0LE_1LB0LE_1RF0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA1RA_0RF0RE_1RB0RE_1LF0LG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_18 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RE_1RA0LA_0RF1RG_0LD1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LE_1LA0RA_0LF1LG_0RD1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_19 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_1LF1LE_1RF1LA_---1RG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_1RF1RE_1LF1RA_---1LG_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_20 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RG_1LA0LA_1RA1RF_0RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LG_1RA0RA_1LA1LF_0LA0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RG_1LA0RE_1LF---_0LA1RD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LG_1RA0LE_1RF---_0RA1LD_0LF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1RE1LD_1RC1LA_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1LE1RD_1LC1RA_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LC0RD_1LA1RE_1LF1LG_0LB1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RC0LD_1RA1LE_1RF1RG_0RB1RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3944_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LG_0LF0LE_0LC0LF_1RA1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0RG_0RF0RE_0RC0RF_1LA1RA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
