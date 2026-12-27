(* CTL7D_5552.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5552) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_00 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RE_1LB0LF_1LD1RC_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0LE_1RB0RF_1RD1LC_0RA1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_01 : ~halts (TM_from_str "1RB1LF_0RC0RG_0RD0RB_1RE1LE_1LA---_0LF1RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_0LD0LB_1LE1RE_1RA---_0RF1LB_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_02 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0RC_1RE0LA_1LD1RC_1LC0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RD0LC_1LE0RA_1RD1LC_1RC0RG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_03 : ~halts (TM_from_str "1RB1LF_1LC0LA_---0RD_1RG1RE_1LA1RD_1LG0LF_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_---0LD_1LG1LE_1RA1LD_1RG0RF_0LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_04 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RF1LD_1LE0LC_1LB---_0RD0LA_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1LF1RD_1RE0RC_1RB---_0LD0RA_0LG0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD1RG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA0RB_1LE0RF_1RC1LC_1LE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA0LB_1RE0LF_1LC1RC_1RE1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_07 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_0LE---_0RE0RF_1RA0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_0RE---_0LE0LF_1LA0RG_0RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LG_1RE1RB_0LA1LE_---0RE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RG_1LE1LB_0RA1RE_---0LE_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1RD_---0RE_1LE0LA_1LF1RB_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD1LD_---0LE_1RE0RA_1RF1LB_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_10 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LD0LE_0LE1RA_0RG0RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD---_1RD0RE_0RE1LA_0LG0LF_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_11 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RB_1LE1RE_0RC0LF_0LA1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LB_1RE1LE_0LC0RF_0RA1LG_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_12 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0LA_0RE1RC_1LF0RE_0LE0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0RA_0LE1LC_1RF0LE_0RE0RB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_13 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RA_1LE---_0RE1LF_0RC0LG_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LA_1RE---_0LE1RF_0LC0RG_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_14 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1RE0LF_1LB0LE_0LA1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LB_1LE0RF_1RB0RE_0RA1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_15 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA---_1LE1RD_1LF1LA_1LC1RD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA---_1RE1LD_1RF1RA_1RC1LD_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_16 : ~halts (TM_from_str "1RB1LG_0RC1LB_1RD1RF_1LE1LB_0LF0LA_1RC0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RB_1LD1LF_1RE1RB_0RF0RA_1LC0RB_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_17 : ~halts (TM_from_str "1RB1LG_1LC0LB_0RF1RD_0RC0LE_1LA1LF_1LE1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_0LF1LD_0LC0RE_1RA1RF_1RE1LC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_18 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_1RF0LF_0LC0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_1LF0RF_0RC0LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_19 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LE0LD_0LC0LC_1LF1RA_1LA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_0RE0RD_0RC0RC_1RF1LA_1RA0LF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RC0RD_1LF1LA_1LD1RE_---1LB_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LC0LD_1RF1RA_1RD1LE_---1RB_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_21 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0RD_1LC0LE_1LF1RE_1LA1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0LD_1RC0RE_1RF1LE_1RA1LA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_22 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RE0LD_1RA0LF_0RD0RA_0LG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LE0RD_1LA0RF_0LD0LA_0RG---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_23 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RD1LC_1LB1RE_0RC0LF_0RD1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RA_1LD1RC_1RB1LE_0LC0RF_0LD1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5552_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1RD1LE_1LF0LC_1LA0RF_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_---0RD_1LD1RE_1RF0RC_1RA0LF_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
