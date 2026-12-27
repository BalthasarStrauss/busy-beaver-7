(* CTL7D_5666.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5666) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_00 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RE1LD_0LE1LF_1RA0RB_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LE1RD_0RE1RF_1LA0LB_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_---1LD_1LA1LB_1RB0RF_0LD0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_---1RD_1RA1RB_1LB0LF_0RD0RG_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_02 : ~halts (TM_from_str "1RB0RB_1RC---_1RD0LD_0LE0RF_1LG1LF_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1LD0RD_0RE0LF_1RG1RF_0RG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_03 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RA_1LE0LG_1LB1LE_0LG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LA_1RE0RG_1RB1RE_0RG---_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_04 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0RC_0LB0LE_1LG1LF_0LA---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0LC_0RB0RE_1RG1RF_0RA---_0RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_05 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LB1RE_0LF1LC_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RB1LE_0RF1RC_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_06 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LC0RB_0RE0RG_1LF---_0LF1RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RC0LB_0LE0LG_1RF---_0RF1LA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5666_07 : ~halts (TM_from_str "1RB0RC_1LA1RA_1RF1LD_0LE1LA_1RA1LE_---0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_1LF1RD_0RE1RA_1LA1RE_---0LG_0LA1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_08 : ~halts (TM_from_str "1RB0RC_1LB1LC_0RD0LF_1RE1RD_0RB0LC_---1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_0LD0RF_1LE1LD_0LB0RC_---1RG_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_09 : ~halts (TM_from_str "1RB0RC_1LB1RA_0RD1LE_0RB0LA_0LF0LA_---1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_0LD1RE_0LB0RA_0RF0RA_---1RG_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_10 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RA1LD_1RE0LB_0RG0LF_---1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LA1RD_1LE0RB_0LG0RF_---1LE_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_11 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_1LE1LF_1RA0RE_1LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RA0RD_1RE1RF_1LA0LE_1RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA0LD_1LE1LF_0RA0LE_1LG1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA0RD_1RE1RF_0LA0RE_1RG1RD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_13 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RA0LD_0LE0RG_1RC1LF_0RA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0LA0RD_0RE0LG_1LC1RF_0LA1RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD---_1LE0LG_0RF1LB_1LG1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_0LD---_1RE0RG_0LF1RB_1RG1LF_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_15 : ~halts (TM_from_str "1RB0RC_1RC1RB_1RD1LG_1LE1RF_0RB0LD_1LC0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LB_1LD1RG_1RE1LF_0LB0RD_1RC0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_16 : ~halts (TM_from_str "1RB0RD_0LC0LA_0LD0LC_0RE1LB_0RF1RE_1RG---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_0RD0RC_0LE1RB_0LF1LE_1LG---_1RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_17 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LG_1LE0RF_0LE1RA_0RB0RD_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RG_1RE0LF_0RE1LA_0LB0LD_1RG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_18 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RF_0RF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LF_0LF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_19 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LE0RD_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RE0LD_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_20 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_0LE0LF_0RF1LD_0RG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_0RE0RF_0LF1RD_0LG---_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_21 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_1RE0RB_0RF0RG_0LG---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_1LE0LB_0LF0LG_0RG---_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_22 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1LE0LD_0RB0RG_0RE---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1RE0RD_0LB0LG_0LE---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_23 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LC1RA_1RE0RB_1LF0LA_1LE1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RC1LA_1LE0LB_1RF0RA_1RE1RG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5666_24 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD1LD_0RA1RE_0RF0LB_1LG0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LD1RD_0LA1LE_0LF0RB_1RG0RC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
