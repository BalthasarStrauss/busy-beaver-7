(* CTL7D_2450.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2450) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0LG_1LE0RC_0LB1LA_---0LA_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0RG_1RE0LC_0RB1RA_---0RA_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_01 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RC_1LA0RE_0RF0LF_1LE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LC_1RA0LE_0LF0RF_1RE0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LA_1RD1LC_1LE1LF_0LG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RA_1LD1RC_1RE1RF_0RG---_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_03 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_0LG1LA_0LF0LD_1LA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_0RG1RA_0RF0RD_1RA0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RA_1LE0LD_1LF0LA_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LA_1RE0RD_1RF0RA_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_05 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD0RF_0RE0LB_1RF0LA_0LB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD0LF_0LE0RB_1LF0RA_0RB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_06 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_1RA1LD_---1LF_1RE0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_1LA1RD_---1RF_1LE0RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_07 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0LG_1RA1LD_1RG1LF_0RA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0RG_1LA1RD_1LG1RF_0LA0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RC_1LA1LA_1RF0LD_0LC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LC_1RA1RA_1LF0RD_0RC0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_10 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RG_1LE0RE_1LA0LA_0LE0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LG_1RE0LE_1RA0RA_0RE0RE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_11 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RG_1LF0LF_1RD0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LG_1RF0RF_1LD0RE_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_12 : ~halts (TM_from_str "1RB1LF_0LC0LB_1RF1RD_1LE1RA_1LB1LE_1RF0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RB_1LF1LD_1RE1LA_1RB1RE_1LF0LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_13 : ~halts (TM_from_str "1RB1LF_0LC0LG_0RD0LC_1RE---_1LA0RC_1LB0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_0LD0RC_1LE---_1RA0LC_1RB0RE_0RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RE1RD_1RE1RC_1LA0LG_1RD1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_0LE1LD_1LE1LC_1RA0RG_1LD1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_15 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RD1LC_1RE0LD_1RA0RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_1LD1RC_1LE0RD_1LA0LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_16 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RD1RC_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1LD1LC_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_17 : ~halts (TM_from_str "1RB1LF_0RC0LG_1LD1RA_0LD1RE_1LE0LA_0RB0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RG_1RD1LA_0RD1LE_1RE0RA_0LB0LF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_18 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LC1LD_1LA0LD_0RB1LA_1LG0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RC1RD_1RA0RD_0LB1RA_1RG0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_19 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RB_1LE1RE_---0LF_1LG0LA_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD1LB_1RE1LE_---0RF_1RG0RA_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_20 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LF_1LE1RA_---1LC_0LG0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0RF_1RE1LA_---1RC_0RG0RE_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_21 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA0RF_0RE0LF_1RC0RG_0LA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA0LF_0LE0RF_1LC0LG_0RA1RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_22 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD1RB_1LE---_1LF0LF_0LA0RE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD1LB_1RE---_1RF0RF_0RA0LE_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_23 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LA1LA_1RE1LD_0RB0RD_0LC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1RA1RA_1LE1RD_0LB0LD_0RC0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2450_24 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LD1LC_1RA0LA_0LG0RD_0RB0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RD1RC_1LA0RA_0RG0LD_0LB0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
