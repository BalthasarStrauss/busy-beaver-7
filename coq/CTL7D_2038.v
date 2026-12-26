(* CTL7D_2038.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2038) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA1LD_0LC1LB_0LD1RF_1RA1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LA1RD_0RC1RB_0RD1LF_1LA1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA1LD_0LC1LF_1RG1LD_0RB1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LA1RD_0RC1RF_1LG1RD_0LB1RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF0RA_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF0LA_0LD1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF0RC_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF0LC_0LD1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF1LA_0RD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF1RA_0LD0LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF1RB_0RD1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF1LB_0LD1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_0RF0RF_0LC0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_0LF0LF_0RC0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_0RF1RD_0LC0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_0LF1LD_0RC0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_1LA0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_1RF1RF_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_1LF1LF_1LA0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD1LB_1RA1RE_0RA0LF_0LC0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD1RB_1LA1LE_0LA0RF_0RC0LC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_0LC0LF_1RA0RA_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_0RC0RF_1LA0LA_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1LB0LA_---0LF_0RA1LF_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_1RB0RA_---0RF_0LA1RF_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1LB0LA_---0LF_0RA1RG_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_1RB0RA_---0RF_0LA1LG_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1RC1LF_1RA0LC_0LB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_1LC1RF_1LA0RC_0RB0LF_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1LE0LC_0RF1LC_1LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1RE0RC_0LF1RC_1RC1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_16 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_0LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_0RE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_0LE1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_0RE1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LA0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1RD_0RA0LB_1LB---_1LD0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF1LD_0LA0RB_1RB---_1RD0RF_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_0RE0LB_1LF1LE_0RG0LE_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_0LE0RB_1RF1RE_0LG0RE_0RE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_1LE0LD_1LA0LB_1LE1LA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_1RE0RD_1RA0RB_1RE1RA_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_0LE0LD_1LA0LF_1RA1LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_0RE0RD_1RA0RF_1LA1RG_0RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2038_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LC_1LA0LE_0RC1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RC_1RA0RE_0LC1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
