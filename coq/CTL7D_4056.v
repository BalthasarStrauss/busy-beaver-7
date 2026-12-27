(* CTL7D_4056.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4056) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_00 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RE_0LF0LA_1RC0LA_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LE_0RF0RA_1LC0RA_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_01 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RA_1RE0LD_1LF0RG_0LG1LF_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0LA_1LE0RD_1RF0LG_0RG1RF_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_02 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD---_1RF1LB_1RD0LD_1LA0LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD---_1LF1RB_1LD0RD_1RA0RG_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_03 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1RE_1RF0RC_1LE1RD_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1LE_1LF0LC_1RE1LD_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_04 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB1RD_1LE1RA_---1LF_1LA0LB_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB1LD_1RE1LA_---1RF_1RA0RB_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_05 : ~halts (TM_from_str "1RB1RA_0LC0RA_---1RD_0LE1LD_1RA0LF_1LG1RG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_---1LD_0RE1RD_1LA0RF_1RG1LG_1RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_06 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1RG_1RE0LE_1LB1LF_1RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1LG_1LE0RE_1RB1RF_1LD0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_07 : ~halts (TM_from_str "1RB1RA_0RC0LF_0RD1RA_0LE---_1LF1LE_0LG0LB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_0LD1LA_0RE---_1RF1RE_0RG0RB_0LB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_08 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0LG_1LE1LF_1RA0LD_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RD0RG_1RE1RF_1LA0RD_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4056_09 : ~halts (TM_from_str "1RB1RA_0RC0RE_0RD---_1LD1RB_0RA1LF_0LG0LF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0LD---_1RD1LB_0LA1RF_0RG0RF_1LC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_10 : ~halts (TM_from_str "1RB1RA_0RC1LE_1LD1RE_1LB1LG_0RA1LF_---1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1RD1LE_1RB1RG_0LA1RF_---1RG_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4056_11 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD0LE_1LC---_1LF0LG_0RA1LE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD0RE_1RC---_1RF0RG_0LA1RE_1RC1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_12 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1LA_1LE0LE_1RF0LD_0RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1RA_1RE0RE_1LF0RD_0LA0LD_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_13 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_0RG0RF_0RC1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_0LG0LF_0LC1LD_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_14 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LD0LB_1LE0LG_1RA---_1LD1RC_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1RD0RB_1RE0RG_1LA---_1RD1LC_1RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB0LD_0LE1LB_1RC0LF_0LG1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LB0RD_0RE1RB_1LC0RF_0RG1RB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_16 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LA0LC_1RE---_1RF1RE_0LA1LG_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RA0RC_1LE---_1LF1LE_0RA1RG_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_17 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1LA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1RA0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_0LE1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_0RE1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_19 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LC_1RE0LF_0RD1RA_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RC_1LE0RF_0LD1LA_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_20 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LF0RB_1LE1RG_---0LB_0LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RF0LB_1RE1LG_---0RB_0RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_21 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RA0LC_0RF1RG_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LA0RC_0LF1LG_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_22 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1LA0RC_0RG---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1RA0LC_0LG---_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_23 : ~halts (TM_from_str "1RB1RA_1RC---_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4056_24 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RB_1LA1LE_1LF1LB_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LB_1RA1RE_1RF1RB_0LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
