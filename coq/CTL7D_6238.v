(* CTL7D_6238.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6238) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_00 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0RF_1LD1LE_0LB0RC_0LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0LF_1RD1RE_0RB0LC_0RA1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_01 : ~halts (TM_from_str "1RB0LE_1LC---_1LC0LD_1RE0RG_1RF1LC_1RA0RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RC0RD_1LE0LG_1LF1RC_1LA0LF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD---_1LD1LE_1RG1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD---_1RD1RE_1LG1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RD_0RB0LE_1LA1LG_0LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LD_0LB0RE_1RA1RG_0RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_04 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD0RG_1RE0LD_1RG0LA_---1RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD0LG_1LE0RD_1LG0RA_---1LC_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_05 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RE0RD_---0RC_0RF1RE_1LG0LB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LE0LD_---0LC_0LF1LE_1RG0RB_1RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_06 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LA0RD_1LB0RE_0RF1RD_0LD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_0RA0LD_1RB0LE_0LF1LD_0RD0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_1RB0LE_1LA1LD_0LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_1LB0RE_1RA1RD_0RD1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RC_1LE0LD_0RB0LA_1LB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LC_1RE0RD_0LB0RA_1RB1RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE0LD_0RC0LC_1RG1LA_1RA---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE0RD_0LC0RC_1LG1RA_1LA---_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_10 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_1LE0RG_1LA0LA_1LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LA_1RD0RF_1RE0LG_1RA0RA_1RC0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_11 : ~halts (TM_from_str "1RB0RA_1LB1LC_0RD1RE_1LA0LE_1LF1RD_1LG---_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB1RC_0LD1LE_1RA0RE_1RF1LD_1RG---_0RD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0LG_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0RG_1LG1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_13 : ~halts (TM_from_str "1RB0RB_0RC1LG_0RD0LE_1RE---_1LE0LF_0LF1RG_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_0LD0RE_1LE---_1RE0RF_0RF1LG_0LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_14 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LC1RA_1RG0RE_0RF0RD_0RB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RC1LA_1LG0LE_0LF0LD_0LB1RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_15 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RC_0RA0LE_0LE1RB_1LG---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LC_0LA0RE_0RE1LB_1RG---_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_16 : ~halts (TM_from_str "1RB0RC_0RC0LC_0LD0RG_1LE0RG_1LC1LF_1RA---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_0RD0LG_1RE0LG_1RC1RF_1LA---_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_17 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LA1LD_0RE0LC_1LC1RE_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RA1RD_0LE0RC_1RC1LE_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_18 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RG0LD_1LE1LF_1RA1LB_0LB---_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LG0RD_1RE1RF_1LA1RB_0RB---_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_19 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RB1LD_1LF---_0RD0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LB1RD_1RF---_0LD0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_20 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_1RE0RF_1LA---_0RG0RD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_1LE0LF_1RA---_0LG0LD_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_21 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LB1RD_1LB0RE_0RF0RG_1LD---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RB1LD_1RB0LE_0LF0LG_1RD---_1RG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_22 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_0RF0LG_0RB1RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_0LF0RG_0LB1LG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_23 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD---_0RE1LA_1LG0RF_0RD0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD---_0LE1RA_1RG0LF_0LD0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6238_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB1LD_0LB1RE_0RA0LF_1LG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB1RD_0RB1LE_0LA0RF_1RG0RC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
