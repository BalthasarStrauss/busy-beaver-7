(* CTL7D_2697.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2697) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1RA0LC_1RA1LD_1RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1LA0RC_1LA1RD_1LG---_1LC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LC_1LE1RD_1RB1LF_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RC_1RE1LD_1LB1RF_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1RA1LE_1LB0LE_0LF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1LA1RE_1RB0RE_0RF1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_1RA1RD_---1LE_1LB0LB_1LB0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1LA1LD_---1RE_1RB0RB_1RB0LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LD0RB_1RE0LD_0RA---_0RG0LC_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_0RD0LB_1LE0RD_0LA---_0LG0RC_1LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_05 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RA0RD_0RC1RE_1LB0LB_1RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LA0LD_0LC1LE_1RB0RB_1LG0LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LG_1RF1LC_1LB0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RG_1LF1RC_1RB0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LE1LD_0RD0RE_1RB0LC_1RG---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RE1RD_0LD0LE_1LB0RC_1LG---_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_08 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RA0LD_0LE0LG_0LB1RB_0RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LA0RD_0RE0RG_0RB1LB_0LG---_0LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1LE0RB_1RA0RG_0RE---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD0RC_1RE0LB_1LA0LG_0LE---_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_10 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0LE0LD_1RE0RF_1RG0LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_0RE0RD_1LE0LF_1LG0RC_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_11 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LE_1RA0LC_0LC1LC_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RE_1LA0RC_0RC1RC_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD0RG_1RE1LB_1LF0RA_0LD0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0RD0LG_1LE1RB_1RF0LA_0RD0RB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2697_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RE_1RF1LC_---1LA_0RG0RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LE_1LF1RC_---1RA_0LG0LA_0LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LF0LE_0LF0LC_1RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LB_1RF0RE_0RF0RC_1LB1RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_15 : ~halts (TM_from_str "1RB1RF_1RC0RD_1RD1RA_1LE1LD_1LB0LD_---0RG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1LD1LA_1RE1RD_1RB0RD_---0LG_0RC0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_16 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RE_1LF1LE_0RF0RD_1RA0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LE_1RF1RE_0LF0LD_1LA0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_17 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LB_1RE0LC_0RD1RF_1RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_0RD1RB_1LE0RC_0LD1LF_1LA1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_18 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RA_1LA0LD_0RA1RB_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1LA_1RA0RD_0LA1LB_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_19 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE0LD_0RC1LB_1RF1RD_1LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE0RD_0LC1RB_1LF1LD_1RB1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_20 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RC1LB_0RG0RE_1RF---_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1LC1RB_0LG0LE_1LF---_1RG0RF_0LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2697_21 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LG_1LE1LF_0RA0LF_1LG1LD_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RG_1RE1RF_0LA0RF_1RG1RD_1LE1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_22 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD0RA_1LE1LA_0LF0LD_1LB1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0LD0LA_1RE1RA_0RF0RD_1RB1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_23 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RB_0LE0LD_1RF0LC_1LC---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LB_0RE0RD_1LF0RC_1RC---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2697_24 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA0RB_0LE1LD_1RF1LC_1RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RA0LB_0RE1RD_1LF1RC_1LG0RC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
