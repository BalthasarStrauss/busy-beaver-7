(* CTL7D_3353.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3353) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RA1RD_1RE0RF_1LF0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LA1LD_1LE0LF_1RF0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_01 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RF1LD_1LE1LG_1LA1LD_1RA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1LF1RD_1RE1RG_1RA1RD_1LA0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD1RD_1LE0RB_0LA1LD_1RB1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD1LD_1RE0LB_0RA1RD_1LB1RG_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_0LD1RB_1LC1LE_0LA1LE_0LE1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_0RD1LB_1RC1RE_0RA1RE_0RE1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE---_0LA1LE_1LE1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE---_0RA1RE_1RE1RG_1RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1RE0RA_1RC0RF_1LC1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1LE0LA_1LC0LF_1RC1RA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LC1LD_0RE1RF_1RG0LF_1RA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RC1RD_0LE1LF_1LG0RF_1LA0RE_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_07 : ~halts (TM_from_str "1RB0LF_0RC1LB_0LD1RD_0RE0RG_1LF---_1LA0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_0RD1LD_0LE0LG_1RF---_1RA0RA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_08 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RA_1LC1LE_1LA1RF_1LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0LD0LA_1RC1RE_1RA1LF_1RG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_09 : ~halts (TM_from_str "1RB0LF_0RC1LD_0RD0LB_1RE1LD_1LA1LG_0RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_0LD0RB_1LE1RD_1RA1RG_0LE1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_10 : ~halts (TM_from_str "1RB0LF_0RC1LD_1RD0LA_1LE0RC_1LA0RB_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1LD0RA_1RE0LC_1RA0LB_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3353_11 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RG_1LE---_1RA0RB_1RB0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0LG_1RE---_1LA0LB_1LB0RG_1RF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0RG_1LE0RF_1RF1LF_1RA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0LG_1RE0LF_1LF1RF_1LA0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_13 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LD_1LE0RB_1RE0LF_1LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD0RD_1RE0LB_1LE0RF_1RC1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_14 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LC1RD_0RE---_1LF1RB_1LA0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RC1LD_0LE---_1RF1LB_1RA0RA_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_15 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1LF_1LE1LD_0RA1RA_1RE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1RF_1RE1RD_0LA1LA_1LE0RC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_16 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RD0LA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LD0RA_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA1RD_1RA1RE_1LF0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA1LD_1LA1LE_1RF0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_18 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE1LD_0LE1LB_1LA0RA_1LG---_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE1RD_0RE1RB_1RA0LA_1RG---_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC0LD_1LA1RB_1RA---_1RG0RF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC0RD_1RA1LB_1LA---_1LG0LF_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_1LA0LA_1RB1RA_1RB0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RG0RD_1RA0RA_1LB1LA_1LB0RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LB1RB_1RD0RD_0LC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RB1LB_1LD0LD_0RC1RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_22 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA---_0RB1LA_1LG0LE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA---_0LB1RA_1RG0RE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LG_0RA0LB_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RG_0LA0RB_1LE1LE_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3353_24 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_0LE0LA_1RE1LA_1RB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_0RE0RA_1LE1RA_1LB0LG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
