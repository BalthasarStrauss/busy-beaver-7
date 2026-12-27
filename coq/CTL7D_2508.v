(* CTL7D_2508.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2508) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RF0LD_1RE0LE_1LB---_0RG1RF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0LF0RD_1LE0RE_1RB---_0LG1LF_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA1LD_0LC0LF_0RA0LE_0LG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA1RD_0RC0RF_0LA0RE_0RG---_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_1LE1LA_1LA0RC_1LD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG0RD_1RE1RA_1RA0LC_1RD1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_03 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LD1LA_1RE0LC_0RF1RA_1LB0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_0RD1RA_1LE0RC_0LF1LA_1RB0LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_04 : ~halts (TM_from_str "1RB1LD_0LC---_0RA0LD_1RE0LG_0RF0RC_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LA0RD_1LE0RG_0LF0LC_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_05 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LA1LC_0RE1LF_---1LA_1RG0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LA_1RA1RC_0LE1RF_---1RA_1LG0RG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_06 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LB0LD_1RE0LA_1RA0RF_0LD0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1RB0RD_1LE0RA_1LA0LF_0RD0LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_07 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA1LE_0LE0LC_1RF0LA_1RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA1RE_0RE0RC_1LF0RA_1LD0LG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_08 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RE_0LE0LA_1RB0RF_0RG1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LE_0RE0RA_1LB0LF_0LG1RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_09 : ~halts (TM_from_str "1RB1LD_1LB1LC_0RD1LF_---1RE_0RF1RA_1LC0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_0LD1RF_---1LE_0LF1LA_1RC0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_10 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_0LE1LA_1RF0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_0RE1RA_1LF0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_11 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1LB_0LE0RF_1RA0LB_0RG1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA1RB_0RE0LF_1LA0RB_0LG1LD_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RF0RA_0LE---_1RC1LF_0LG1LB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LF0LA_0RE---_1LC1RF_0RG1RB_1RD1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1LD_1RE0LA_0LC0RF_1RA0LE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1RD_1LE0RA_0RC0LF_1LA0RE_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_14 : ~halts (TM_from_str "1RB1LD_1LC1RD_0LD0LC_0RE1LF_1LA1RE_1LG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_0RD0RC_0LE1RF_1RA1LE_1RG0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_15 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RG1LD_1LA0LA_0RB0RF_0RC1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LG1RD_1RA0RA_0LB0LF_0LC1LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_16 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RC_1LA1LE_0RG0LF_1LD0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LC_1RA1RE_0LG0RF_1RD0LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_17 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LF1RA_0LG1LA_1LE0RC_0RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RF1LA_0RG1RA_1RE0LC_0LA1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_18 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD0LC_0LE0LC_1RF0LA_0RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RD0RC_0RE0RC_1LF0RA_0LG---_0LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_19 : ~halts (TM_from_str "1RB1LD_1RC0LC_1RD1RF_0LE1LF_0LB1LE_1LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1LD1LF_0RE1RF_0RB1RE_1RA0LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_20 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA---_1RE0LB_0RA1RF_0RG1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA---_1LE0RB_0LA1LF_0LG1LF_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_21 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LC0RA_1LE0LF_1LA1RE_0LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RC0LA_1RE0RF_1RA1LE_0RG1RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_22 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RA0LE_1RF0LC_0RG---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LA0RE_1LF0RC_0LG---_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_1LA1LE_1LF0LA_1RB0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_1RA1RE_1RF0RA_1LB0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2508_24 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RC_1LA0LA_0RD1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LC_1RA0RA_0LD1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
