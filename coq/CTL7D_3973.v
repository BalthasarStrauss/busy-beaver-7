(* CTL7D_3973.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3973) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_00 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LC0LD_1LF1LE_0LB1LC_1LG---_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RC0RD_1RF1RE_0RB1RC_1RG---_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_01 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD0RF_1RE0RG_1LF---_1RA1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1LD0LF_1LE0LG_1RF---_1LA1RG_1LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_02 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1RF_0LB0LE_1LF0LD_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1LF_0RB0RE_1RF0RD_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_03 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0RA_0LF0LE_---1LD_0LG0LF_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0LA_0RF0RE_---1RD_0RG0RF_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_04 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE1LD_1RF0LB_0LA0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE1RD_1LF0RB_0RA0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3973_05 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LF0RD_1RF1LE_0LD0LA_0RG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RF0LD_1LF1RE_0RD0RA_0LG1RD_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_06 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RG1LD_1LE0LA_0RA1LF_0LC0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1LG1RD_1RE0RA_0LA1RF_0RC0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_07 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1LC_0LC1LC_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1RC_0RC1RC_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_08 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RF_1RF0LE_1LD0LD_1RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1LF_1LF0RE_1RD0RD_1LB0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_09 : ~halts (TM_from_str "1RB1RB_1RC1RA_1RD0LF_0RE0LD_1RF1RG_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1LD0RF_0LE0RD_1LF1LG_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3973_10 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA0LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_11 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0LC_---1RE_1LF1LE_1RA0LF_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0RC_---1LE_1RF1RE_1LA0RF_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_12 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1LF_1LE0LD_0LA0LC_---0RB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD1RF_1RE0RD_0RA0RC_---0LB_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_13 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD0LC_1RF1LE_0LC1LB_---0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD0RC_1LF1RE_0RC1RB_---0LG_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_14 : ~halts (TM_from_str "1RB1RC_0LA0RD_1RD0LE_1LC0RB_---1LF_0LG1RC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LD_1LD0RE_1RC0LB_---1RF_0RG1LC_0LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_15 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_0LA0RA_1LD1LF_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_0RA0LA_1RD1RF_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_16 : ~halts (TM_from_str "1RB1RC_0LC0LF_1RE1RD_1RC0RG_1LB0RE_0LB0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RF_1LE1LD_1LC0LG_1RB0LE_0RB0RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_17 : ~halts (TM_from_str "1RB1RC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_18 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RF_0LE1LE_0LF0LD_1RA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RC_1RD1LF_0RE1RE_0RF0RD_1LA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_19 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD0LG_0LE0RC_1LF0LC_0LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD0RG_0RE0LC_1RF0RC_0RG---_0LA1RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_20 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD---_1LE1RD_1RG1LF_0LD0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD---_1RE1LD_1LG1RF_0RD0RE_1LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_21 : ~halts (TM_from_str "1RB1RC_1LA0LD_1LD1RC_1RG1LE_0LF1LB_0RC0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_1RD1LC_1LG1RE_0RF1RB_0LC0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_22 : ~halts (TM_from_str "1RB1RC_1LA1LB_1LF1RD_1RE1RA_1LF0RG_1LD0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_1RF1LD_1LE1LA_1RF0LG_1RD0RF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_23 : ~halts (TM_from_str "1RB1RC_1LA1LG_0RB1LD_---0RE_0LF1LE_1RG0LC_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RG_0LB1RD_---0LE_0RF1RE_1LG0RC_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3973_24 : ~halts (TM_from_str "1RB1RC_1LB0RA_0RD0LF_1LE0LE_1LA0RD_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_0LD0RF_1RE0RE_1RA0LD_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
