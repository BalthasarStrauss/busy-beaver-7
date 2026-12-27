(* CTL7D_5613.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5613) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_1LA0LB_0LG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1RE0RF_1RA0RB_0RG---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF1LD_0RE---_1LB0LC_1RA0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF1RD_0LE---_1RB0RC_1LA0RG_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RF0LD_1RA1LE_0LC0LG_1RA0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0LF0RD_1LA1RE_0RC0RG_1LA0LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_03 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB0LG_0RC1RF_0LC1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RF_1LE0RD_1RB0RG_0LC1LF_0RC1LA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_04 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RG_1RF---_0RC0RE_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RD_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LD_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1LA_1LF---_0LC0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1RA_1RF---_0RC0RE_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_07 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD1RG_0LG0LE_1RF1LF_0LC---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD1LG_0RG0RE_1LF1RF_0RC---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_08 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RF_1LB0LE_0RB0LD_0LA0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD0LF_1RB0RE_0LB0RD_0RA0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_09 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RF_1LB0LE_0RB0LD_0LA0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD0LF_1RB0RE_0LB0RD_0RA0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_10 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0LA_1RD1LE_1LC1LA_---0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0RA_1LD1RE_1RC1RA_---0RG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_11 : ~halts (TM_from_str "1RB0RB_0LC1LE_---1LD_1LA0LD_0RG0RF_1LC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RE_---1RD_1RA0RD_0LG0LF_1RC1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_12 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RE1LG_0LB1LF_0LA0LC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0LE1RG_0RB1RF_0RA0RC_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_13 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LF_0LE1RC_0LA1LC_0RD1LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1LD0RF_0RE1LC_0RA1RC_0LD1RG_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_14 : ~halts (TM_from_str "1RB0RB_0RC0RG_1LD1LF_0RE---_1LC1RE_1LA0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1RD1RF_0LE---_1RC1LE_1RA0RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_15 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_1LG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RE1LC_0RA1RF_1RG1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_16 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---1RF_0LA1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_0RE0RF_---1LF_0RA1RG_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_17 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD1RC_1LA1RF_1LB0LF_0RG0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD1LC_1RA1LF_1RB0RF_0LG0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_18 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_0LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LC_0RA1RC_0RG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_19 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0LA1LC_0LG1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LD_0RA1RC_0RG1RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_20 : ~halts (TM_from_str "1RB0RB_0RC1RG_0RD0RB_0RE0RG_1LF---_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_0LD0LB_0LE0LG_1RF---_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RF0LD_1LE0RG_0LC0LE_0RD1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LF0RD_1RE0LG_0RC0RE_0LD1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_22 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD1LC_0RE0LA_1LD1RF_0RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD1RC_0LE0RA_1RD1LF_0LA1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_23 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1LF0LG_1RF0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RF1RD_1RE0RC_1RF0RG_1LF0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5613_24 : ~halts (TM_from_str "1RB0RB_1LC1RC_1RE0LD_1RC1RB_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1LE0RD_1LC1LB_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
