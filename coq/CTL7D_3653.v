(* CTL7D_3653.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3653) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_00 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LA_0RE1RF_1RA1LF_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RA_0LE1LF_1LA1RF_0LA0LG_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3653_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LD_0RE1RF_1RB0LF_1RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RD_0LE1LF_1LB0RF_1LD1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0LD1RE_1RB---_0RG0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0RD1LE_1LB---_0LG0LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_0LE---_1RF1RB_1RB0RD_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_0RE---_1LF1LB_1LB0LD_0LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_04 : ~halts (TM_from_str "1RB0LC_1LC---_0RD1RC_1LE0RG_1LF1RD_1RE0LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LD1LC_1RE0LG_1RF1LD_1LE0RA_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_05 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LD0LD_1LA0LB_0RA0RF_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RD0RD_1RA0RB_0LA0LF_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_0LF0RD_1LG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_0RF0LD_1RG1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_07 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_1RD0LF_1LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_1LD0RF_1RG0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA1RD_0RA0LE_1LD1LE_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA1LD_0LA0RE_1RD1RE_1LA1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LC_0RE0LF_1RE0RF_1RA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_0RD0RC_0LE0RF_1LE0LF_1LA0RB_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_10 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LD0RD_1RF1LE_1LC---_1RA0LB_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_0RD0LD_1LF1RE_1RC---_1LA0RB_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_1RE0RB_1RB0LF_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_1LE0LB_1LB0RF_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_1LE---_1RB1LG_1LB0RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_1RE---_1LB1RG_1RB0LE_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_13 : ~halts (TM_from_str "1RB0LC_1RC---_0RD0LA_0LE1RG_1LF0RA_1LC1LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD0RA_0RE1LG_1RF0LA_1RC1RE_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_14 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_1RG1LE_0LA1LE_1RD0LA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_1LG1RE_0RA1RE_1LD0RA_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_15 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RF_---1LB_1RF1LE_0RB0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LF_---1RB_1LF1RE_0LB0RG_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_16 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1LF_0LE0RB_1LA1LE_0LD1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD1RF_0RE0LB_1RA1RE_0RD1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_17 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RF_1RB0RE_0RG---_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RC_1LE0LF_1LB0LE_0LG---_0RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_18 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LA_0RE0LG_1RF1RC_0LG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RA_0LE0RG_1LF1LC_0RG---_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_19 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RG_1RC0LE_1RF0LD_1RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LG_1LC0RE_1LF0RD_1LA1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_20 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_21 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1RC1LC_0RF0RC_---1RG_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_1LC1RC_0LF0LC_---1LG_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_22 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LG_1LA0LE_1LF1RF_0RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RG_1RA0RE_1RF1LF_0LB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_23 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RC_1LE1LF_0RC0LC_1LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LC_1RE1RF_0LC0RC_1RC0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3653_24 : ~halts (TM_from_str "1RB0LD_0LC---_0RF1LD_0LE0RA_1RC1RB_1RG1RC_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0LF1RD_0RE0LA_1LC1LB_1LG1LC_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
