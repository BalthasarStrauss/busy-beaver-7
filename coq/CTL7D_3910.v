(* CTL7D_3910.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3910) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_00 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0LF1LE_1LA1RA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0RF1RE_1RA1LA_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_01 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LA---_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RA---_1RD1LD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_02 : ~halts (TM_from_str "1RB0LG_0LC1LC_0LD1LC_1RE1LA_0RF0LC_1LA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_0RD1RC_1LE1RA_0LF0RC_1RA0LC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_0LD1LC_1RE1LA_0RF0LC_1LA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_0RD1RC_1LE1RA_0LF0RC_1RA0LC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD1RG_1LB---_1RF1LE_1RC1RA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD1LG_1RB---_1LF1RE_1LC1LA_0LE0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_1LE---_0LF1LE_1LA1RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_1RE---_0RF1RE_1RA1LA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_1RE0LC_1RA1LF_---0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LE_1LE0RC_1LA1RF_---0RD_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1LA_0LE1LF_1RA1LD_1LA---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1RA_0RE1RF_1LA1RD_1RA---_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3910_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_0LD0RG_1LE---_1LA0LC_1RE0RA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0RD0LG_1RE---_1RA0RC_1LE0LA_0LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LC1LD_0LE1LA_0RA0LC_1RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1RC1RD_0RE1RA_0LA0RC_1LG0RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_10 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RC_1LE0RF_1LA0LD_0RB1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LC_1RE0LF_1RA0RD_0LB1LD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_11 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LA_1LB0RB_0LF0LB_1LC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RA_1RB0LB_0RF0RB_1RC0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_12 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD1RF_1LE---_1RG0LA_0RB1RE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_0RD1LF_1RE---_1LG0RA_0LB1LE_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_13 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_1RE1LC_1RA0RE_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_1LE1RC_1LA0LE_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_14 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_0RG1RE_0RC---_1LC1LA_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_0LG1LE_0LC---_1RC1RA_1LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_15 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF0LD_1LE1LA_0LC0LE_1RF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LF0RD_1RE1RA_0RC0RE_1LF0LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_16 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_1RB1LE_0LF1LF_0LB1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_1LB1RE_0RF1RF_0RB1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1RB_0RB1LA_0RF---_1LA1LF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1LB_0LB1RA_0LF---_1RA1RF_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1LA0RB_1RF0LB_0RB0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RD0RB_1RA0LB_1LF0RB_0LB0LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_19 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_1RD0RE_1LB1RF_1LG1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_1LD0LE_1RB1LF_1RG1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_20 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RD0RB_1LA0RE_1RF1LE_---0RA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LD0LB_1RA0LE_1LF1RE_---0LA_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_21 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE1RD_---0RB_0LF0RB_1LA0RC_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE1LD_---0LB_0RF0LB_1RA0LC_0RC0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_22 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LE0LD_0RB0RB_1RD0LA_---0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RE0RD_0LB0LB_1LD0RA_---0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD0LB_1RE0RC_0RA---_0LA0RD_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LD0RB_1LE0LC_0LA---_0RA0LD_0RF0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3910_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_0LB0LC_---0RB_1RA1RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_0RB0RC_---0LB_1LA1LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
