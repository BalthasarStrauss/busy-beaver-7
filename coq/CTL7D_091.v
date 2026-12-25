(* CTL7D_091.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 91) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_00 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LF0LD_1RE1LE_0RA1LG_0LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1RF0RD_1LE1RE_0LA1RG_0RA0RF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_01 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RF0LD_1LA0LB_0LC---_0LA1RG_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0LF0RD_1RA0RB_0RC---_0RA1LG_1LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_02 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LA0LD_1RA0LC_1RD1RF_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RA0RD_1LA0RC_1LD1LF_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_03 : ~halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0RE0LF_0LB0RE_1RC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1LA0RD_0LE0RF_0RB0LE_1LC1RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_0LE0LC_1LA0LG_0RE0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_0RE0RC_1RA0RG_0LE0LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_05 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE1LD_0LE---_0RF0LB_1RA1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE1RD_0RE---_0LF0RB_1LA1LG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE1LD_1LC0LC_0RE0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE1RD_1RC0RC_0LE0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_07 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RA0LD_1LE0LE_0LF1RG_0RA1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LA0RD_1RE0RE_0RF1LG_0LA1RA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_08 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_0LB0RG_0LB1RF_0RD0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_0RB0LG_0RB1LF_0LD0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_09 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LB_0RF0RA_0RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RB_0LF0LA_0LG1LE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_10 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB0LF_0RF0RA_0RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB0RF_0LF0LA_0LG1LE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_11 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LD1LC_1RE0LG_1RF0RE_1RA0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0RD1RC_1LE0RG_1LF0LE_1LA0LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_12 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RE0LD_1LE0LD_0LB0RF_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_0LE0RD_1RE0RD_0RB0LF_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_13 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1LE0LG_0LF0LB_1LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_1RE0RG_0RF0RB_1RB0RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1LE1LG_0LF0LB_1LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_1RE1RG_0RF0RB_1RB0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_15 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA0LD_1LE1LG_1RB0LB_1LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA0RD_1RE1RG_1LB0RB_1RB0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_16 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LE1RD_1LG0RB_0RD1LF_0LD0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0RE1LD_1RG0LB_0LD1RF_0RD0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_17 : ~halts (TM_from_str "1RB0RC_1LC1RA_0LF1LD_0RE1LG_0RB0LB_1RE---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0RF1RD_0LE1RG_0LB0RB_1LE---_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_18 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE0LD_1LC0LE_1RF1RD_0RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE0RD_1RC0RE_1LF1LD_0LB0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_19 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LE0LD_1LC0LG_1RF---_1LD0RB_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RE0RD_1RC0RG_1LF---_1RD0LB_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_20 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE0LD_1LC0LF_---1LD_1RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE0RD_1RC0RF_---1RD_1LG1LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_21 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RE0LD_1LC1LF_---1LD_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LE0RD_1RC1RF_---1RD_1LG0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_091_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RF0LD_0LE0LG_0RB1RB_---1LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LF0RD_0RE0RG_0LB1LB_---1RD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_091_23 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_0LE0RG_0LF0LE_1RF0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_0RE0LG_0RF0RE_1LF0LC_---1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_091_24 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1RE0RE_---1LF_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1LE0LE_---1RF_0RG0RF_1LG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
