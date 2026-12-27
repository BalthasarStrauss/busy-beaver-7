(* CTL7D_2730.v — 23 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2730) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_00 : ~halts (TM_from_str "1RB1RF_1RC1LB_0LD0LF_1LE1LD_0RA1LG_0LG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_0RD0RF_1RE1RD_0LA1RG_0RG1LE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_01 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1LD_1LE0LD_1LC0LF_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF1RD_1RE0RD_1RC0RF_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_02 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_0RE1LC_1RB1LB_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_1LE1RD_0LE1RC_1LB1RB_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_03 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LE0RD_0RB1RA_1LF0LA_0RB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RE0LD_0LB1LA_1RF0RA_0LB0RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LE0RD_0RB0LD_1LD0LA_0RB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RE0LD_0LB0RD_1RD0RA_0LB1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_05 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RA0LD_1RC0LE_1RF1LD_1LC---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1LA0RD_1LC0RE_1LF1RD_1RC---_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2730_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1RA_1LB1RE_0LF0LD_1RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD1LA_1RB1LE_0RF0RD_1LG1RE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE0LE_1RB1LF_1RG0RG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE0RE_1LB1RF_1LG0LG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2730_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LE1LA_1RC1LF_1LE0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RE1RA_1LC1RF_1RE0RE_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_10 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LA0LG_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RE1RD_1RA0RG_0LA1RF_0RG---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0RA0LD_1LA0LG_1RF---_0RE1RC_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0LA0RD_1RA0RG_1LF---_0LE1LC_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_0RE0LA_0LB1RA_1RB1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD0RC_0LE0RA_0RB1LA_1LB1LC_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_0LD0LC_1RE0RA_1RD0LF_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0RD0RC_1LE0LA_1LD0RF_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_14 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_1RE---_0RB1RF_0LF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_1LE---_0LB1LF_0RF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_15 : ~halts (TM_from_str "1RB1RG_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_16 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_0LE0LD_0LF1RA_1RF0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_0RE0RD_0RF1LA_1LF0LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_17 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LD_0LE0LC_1RE0RF_1RA---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RD_0RE0RC_1LE0LF_1LA---_1LD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_19 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RF0LE_1LD1LE_0RA1LA_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD0LD_1LF0RE_1RD1RE_0LA1RA_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_20 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1LA_---1LE_1RC1LF_1LE0LC_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1RA_---1RE_1LC1RF_1RE0RC_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_21 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_1LE0RF_1LC1LE_---1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_1RE0LF_1RC1RE_---1RG_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2730_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE1RB_0LB1LF_1LE0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RF_1RE1LB_0RB1RF_1RE0RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
