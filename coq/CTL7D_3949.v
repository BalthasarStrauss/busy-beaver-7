(* CTL7D_3949.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3949) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1RA_1LE1LE_1LA0LD_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD1LA_1RE1RE_1RA0RD_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LA1LA_0RC0LD_0RG0RD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1RA1RA_0LC0RD_0LG0LD_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1RB1LA_1RD0LA_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1LB1RA_1LD0RA_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_0LA0RC_1LA1RE_0LG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_0RA0LC_1RA1LE_0RG1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LF_0RB1LA_1LF---_0LD0LC_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1RF_0LB1RA_1RF---_0RD0RC_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_05 : ~halts (TM_from_str "1RB0LF_0LC---_0RG1RD_1LE0LG_1LC1LF_0LE0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_0LG1LD_1RE0RG_1RC1RF_0RE0RA_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3949_06 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RF1LD_0RE0LB_1RF1RA_1LA1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RG_0LF1RD_0LE0RB_1LF1LA_1RA1LD_---1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_07 : ~halts (TM_from_str "1RB0LF_0LC0RA_---1RD_1RE1LB_1RF1LD_1LA0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_---1LD_1LE1RB_1LF1RD_1RA0RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1RF_0RB1LF_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1LF_0LB1RF_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_09 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1RG_1LB1RA_1LC0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0LB_0LE1LG_1RB1LA_1RC0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_10 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1LC_1RE0LE_1RA1LG_1RE0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RD1RC_1LE0RE_1LA1RG_1LE0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LB0RD_1RE0LG_1LF0RA_1RD0LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RB0LD_1LE0RG_1RF0LA_1LD0RD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_12 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE---_0LA1LE_0RD0LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE---_0RA1RE_0LD0RG_1RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_13 : ~halts (TM_from_str "1RB0LF_0RC0LB_1LD---_0RD1RE_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1RD---_0LD1LE_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LG_1RE0RF_1LA0RD_0LE0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_0LD0RG_1LE0LF_1RA0LD_0RE0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_15 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_0LE1RG_1RC---_1RG0LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_0RE1LG_1LC---_1LG0RA_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_16 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LG_1RE0RA_0RF---_1LC1LF_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RG_1LE0LA_0LF---_1RC1RF_0RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_17 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_0RE1RG_1RF1LA_0LG1LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_0LE1LG_1LF1RA_0RG1RF_0LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_18 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LA_1LD1LA_---0LA_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0RA_1RD1RA_---0RA_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_19 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD---_0LE1LD_1LA1RE_1RG1LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD---_0RE1RD_1RA1LE_1LG1RA_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_20 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RB_0LE1LF_1LA0RB_1LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LB_0RE1RF_1RA0LB_1RG1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_21 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RA_1LE0RD_0LB1LE_---1LG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LA_1RE0LD_0RB1RE_---1RG_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_22 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD1RG_0RE---_1LF0RF_1LA0LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD1LG_0LE---_1RF0LF_1RA0RA_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_23 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1LD_1LA1LF_1RD1RA_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD1RD_1RA1RF_1LD1LA_0LA0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3949_24 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD---_1LD0LE_1RF0LA_1RB1RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD---_1RD0RE_1LF0RA_1LB1LD_1LF0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
