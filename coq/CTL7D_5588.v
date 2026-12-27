(* CTL7D_5588.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5588) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_00 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LD_---1RE_0RF0LG_0RB0RE_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RD_---1LE_0LF0RG_0LB0LE_1RG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_01 : ~halts (TM_from_str "1RB1RD_1LC---_1RG0RA_1LE1RA_0RC0LF_0LE0LD_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LG0LA_1RE1LA_0LC0RF_0RE0RD_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_02 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LD0LC_0LE0LE_1LA0RG_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RD0RC_0RE0RE_1RA0LG_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1LD0RB_1RF0RG_1LB---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1RD0LB_1LF0LG_1RB---_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_04 : ~halts (TM_from_str "1RB1RD_1LC1LC_1LA0RA_1LE1RA_0RA0LF_1LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RC_1RA0LA_1RE1LA_0LA0RF_1RD1RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_05 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LB1RA_1LB0RD_0RF1LF_0RA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RB1LA_1RB0LD_0LF1RF_0LA0RG_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_06 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE0RE_---0LF_0LB1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE0LE_---0RF_0RB1RG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_07 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE1LD_1RB0LF_1RA0RC_0LB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0LE1RD_1LB0RF_1LA0LC_0RB1RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RA_1RG0LE_---1LF_0LC0LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LA_1LG0RE_---1RF_0RC0RF_0LA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RA_1RG0LE_---1LF_0LC0LF_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LA_1LG0RE_---1RF_0RC0RF_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_10 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LD1RC_1LB0RA_0RG1LF_1LE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RD1LC_1RB0LA_0LG1RF_1RE0RF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_11 : ~halts (TM_from_str "1RB1RE_0RC0LB_0LD---_1LE0RG_1LF0RA_0RG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RB_0RD---_1RE0LG_1RF0LA_0LG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_12 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LB1LC_1LD1RA_0RE1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RB1RC_1RD1LA_0LE1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_13 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_0LG1RA_1LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_0RG1LA_1RB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1LC_0LC1RA_0RC0LF_0RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD1RC_0RC1LA_0LC0RF_0LA1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_15 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RF1LD_1LA1LE_1LG0LC_1LC1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0LF1RD_1RA1RE_1RG0RC_1RC1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_16 : ~halts (TM_from_str "1RB1RF_0RC0RB_0RD0LD_1LE0RG_0LE1RA_1LF1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_0LD0RD_1RE0LG_0RE1LA_1RF1RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_17 : ~halts (TM_from_str "1RB1RF_0RC0RF_0LD0RG_1LE0LG_0RA0LB_1RC---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_0RD0LG_1RE0RG_0LA0RB_1LC---_1RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_18 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_0RE0LC_1RA0RF_1LE0RG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RD1RC_0LE0RC_1LA0LF_1RE0LG_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_19 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LG0LD_0RD1LE_1RA0LC_0RG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RG0RD_0LD1RE_1LA0RC_0LG---_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_20 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_0LE0LC_1RA0LG_0RE---_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_0RE0RC_1LA0RG_0LE---_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_21 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LD_0LE0LC_1RA0LB_1RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RD_0RE0RC_1LA0RB_1LG---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_22 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE1LD_0LC---_1RA0RA_1LG0RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RE1RD_0RC---_1LA0LA_1RG0LA_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_23 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LF1LD_1RD0LE_---1LC_1RA0LB_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0RF1RD_1LD0RE_---1RC_1LA0RB_0LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5588_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE1LD_0LC1LG_0RF1LE_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RE1RD_0RC1RG_0LF1RE_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
