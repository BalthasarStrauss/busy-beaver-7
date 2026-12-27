(* CTL7D_5609.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5609) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_00 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RB_1LE1RB_---1LF_1LG1RB_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LB_1RE1LB_---1RF_1RG1LB_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_01 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA0RB_1LE1RB_---1LF_1LG1RG_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA0LB_1RE1LB_---1RF_1RG1LG_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_02 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD1LF_1RD1LE_---1RA_0RG0LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD1RF_1LD1RE_---1LA_0LG0RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_03 : ~halts (TM_from_str "1RB0LD_0LC---_1LE1RD_1RC0RD_1LF1LC_0LB1LG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RE1LD_1LC0LD_1RF1RC_0RB1RG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_04 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LG1LA_0RA1LE_0LF1LC_0LG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0RG1RA_0LA1RE_0RF1RC_0RG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_05 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD---_1RE0LB_1RF1RA_1LD0RD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1LD---_1LE0RB_1LF1LA_1RD0LD_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_06 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LB_1RF0LC_1LD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RB_1LF0RC_1RD1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_07 : ~halts (TM_from_str "1RB0LD_0RC1LG_0RD---_1LE0RF_1RD0LG_1RD0RA_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_0LD---_1RE0LF_1LD0RG_1LD0LA_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LC1RA_---1RE_0RF0LC_0RG0RE_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RC1LA_---1LE_0LF0RC_0LG0LE_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1LD_0LC0LG_0RE1LF_1RB0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RE1RD_0RC0RG_0LE1RF_1LB0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_10 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RE1LE_0LF1LC_0RB---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LE1RE_0RF1RC_0LB---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_11 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LC1LE_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LA1RA_0RC1RE_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_12 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RA_0LG0RE_1RF---_1LG1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RA1LA_0RG0LE_1LF---_1RG1LD_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_13 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RF_0LA0LC_0RF0RE_0RG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LF_0RA0RC_0LF0LE_0LG1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB1LE_1LC0LG_0LA0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RB1RE_1RC0RG_0RA0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_15 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_1LE0RF_0LC0RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_1RE0LF_0RC0LG_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LE_0RA1LD_1RF1LE_1LG1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RE_0LA1RD_1LF1RE_1RG1LA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_17 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_---1LE_0RB1LE_1LG0RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LF_---1RE_0LB1RE_1RG0LG_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_18 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RB_1LE0LA_1LF1LG_0RF0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LB_1RE0RA_1RF1RG_0LF0LC_---1RE") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_19 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1LA1RA_0RF0LA_0LG0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1RA1LA_0LF0RA_0RG0LG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_20 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1LF_1LA---_0RB0RE_0LF1RA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1RF_1RA---_0LB0LE_0RF1LA_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_21 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0RF_1LA0LD_1LF0RB_1RC0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0LF_1RA0RD_1RF0LB_1LC0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_22 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RB_1LB1RC_1LE1LF_0RD0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LB_1RB1LC_1RE1RF_0LD0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_23 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0LB_1LE1RC_1LG1LF_1LG0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1LD0RB_1RE1LC_1RG1RF_1RG0LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5609_24 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RG_1LA1RF_0LD0RA_0LA0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LG_1RA1LF_0RD0LA_0RA0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
