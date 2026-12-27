(* CTL7D_3637.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3637) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_00 : ~halts (TM_from_str "1RB1LF_0LC---_1LD1RC_1LF0LE_1LC1LE_1RA0RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RD1LC_1RF0RE_1RC1RE_1LA0LG_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_01 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE1LD_1LC1RE_1RA0RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE1RD_1RC1LE_1LA0LG_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_---0RD_0RE1RD_1LF1LG_1LA0LE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---0LD_0LE1LD_1RF1RG_1RA0RE_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_03 : ~halts (TM_from_str "1RB1LF_0LC0RF_0RC0LD_1LE1LG_1LA1LB_1RD0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LF_0LC0RD_1RE1RG_1RA1RB_1LD0LE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_04 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LC_1LE0RC_---1LA_1LD0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RA_1LD1RC_1RE0LC_---1RA_1RD0RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_05 : ~halts (TM_from_str "1RB1LF_0LC1RB_0LD1LC_1RE0LE_1RA0LF_---0RG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LB_0RD1RC_1LE0RE_1LA0RF_---0LG_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3637_06 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC0LG_---0RA_1RE0LA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC0RG_---0LA_1LE0RA_1LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3637_07 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RE1RD_0RB0LD_1LA0RF_1RE1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1LE1LD_0LB0RD_1RA0LF_1LE1LD_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3637_08 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RF_1LD1LE_0LA1RG_0LB0LE_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LF_1RD1RE_0RA1LG_0RB0RE_1RF0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_09 : ~halts (TM_from_str "1RB1LF_0RC0LC_1RD1RA_1LE1RG_1LA1LE_0LE1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_1LD1LA_1RE1LG_1RA1RE_0RE1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_10 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD1RA_1LB---_1LA1LG_1LG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD1LA_1RB---_1RA1RG_1RG0RA_1LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_11 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1RA_1LE1RG_1LB0LF_0LE0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1LD1LA_1RE1LG_1RB0RF_0RE0LC_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_12 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_1LE1LA_1LA0RF_1LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LC_1RD1LC_1RE1RA_1RA0LF_1RG0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_13 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0LD_1RE1LG_1LA0LB_0LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD0RD_1LE1RG_1RA0RB_0RC1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RE_1LE0LC_0RA0LD_1RF0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0LE_1RE0RC_0LA0RD_1LF0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_15 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0LD_0RE1LG_1LA1RD_0LC0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0RD_0LE1RG_1RA1LD_0RC0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_16 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0LD_1RE1LG_1LB0LF_0LC0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1LD0RD_1LE1RG_1RB0RF_0RC0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_17 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD1RF_1RE0RC_1LC1RB_1LA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD1LF_1LE0LC_1RC1LB_1RA0RA_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_18 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LE1LD_1RE1LF_0LF0RB_1LG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RE1RD_1LE1RF_0RF0LB_1RG---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_19 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RG1LA_0RC0LE_0LF---_1LD1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LG1RA_0LC0RE_0RF---_1RD1RC_1LA1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_20 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0LA_1RB0RD_1LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0RA_1LB0LD_1RG0RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_21 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA0LD_1LE---_1RA0LG_0RE0LC_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0LA0RD_1RE---_1LA0RG_0LE0RC_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_22 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0LB_1LE---_0RA1RG_0RF1RE_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0RB_1RE---_0LA1LG_0LF1LE_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_23 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RA1LD_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LA1RD_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3637_24 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0LA_1RE0LB_1LA1RG_1LC1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0RA_1LE0RB_1RA1LG_1RC1RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
