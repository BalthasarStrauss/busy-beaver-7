(* CTL7D_1710.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1710) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA1LD_0LC1LF_0RG0RA_1RA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA1RD_0RC1RF_0LG0LA_1LA0RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LF0LD_0LE1LC_0LF0RD_1RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RF0RD_0RE1RC_0RF0LD_1LA0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_02 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LG_1LF1RE_0RA0LA_1RD0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RG_1RF1LE_0LA0RA_1LD0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_03 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD1RA_1LE0LD_1RE0LF_0RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD1LA_1RE0RD_1LE0RF_0LB1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_04 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RD_1LE1RA_1LB---_1LG0LB_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD1LD_1RE1LA_1RB---_1RG0RB_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_05 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RE_0LE0RA_---0RF_1LG0RG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LE_0RE0LA_---0LF_1RG0LG_0RB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RE_1RB1LE_---0LF_1LC1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LE_1LB1RE_---0RF_1RC1RG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_07 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0RF_1LF0LE_1LG1LD_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0LF_1RF0RE_1RG1RD_1LA0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_08 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_09 : ~halts (TM_from_str "1RB0RF_1RC1LG_0RD1RA_0LE0RB_1LF1LE_1RD0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_0LD1LA_0RE0LB_1RF1RE_1LD0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_10 : ~halts (TM_from_str "1RB0RF_1RC1RA_1RD0LE_1RE0LG_1LC1LA_---1RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1LD0RE_1LE0RG_1RC1RA_---1LG_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_11 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_1LE0LD_1LB1LE_0RG0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_1RE0RD_1RB1RE_0LG0RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RA_1LE0LD_1LB1LE_1RC0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LA_1RE0RD_1RB1RE_1LC0LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_13 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_14 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RE1LA_1LC1LB_0RF0LG_0RA1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1LE1RA_1RC1RB_0LF0RG_0LA1LC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_15 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE0LE_0RF0LD_0LA1LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1RE0RE_0LF0RD_0RA1RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_16 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE1RC_1RF1LD_0LG1RF_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE1LC_1LF1RD_0RG1LF_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_17 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD---_1LE0LD_0RA0LF_1LD1LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD---_1RE0RD_0LA0RF_1RD1RG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_18 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RA_1LB1LF_1LE0LF_1LC---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LA_1RB1RF_1RE0RF_1RC---_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_19 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1RB_1LE1RA_0LF0LE_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1LD1LB_1RE1LA_0RF0RE_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_20 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_1RE1LA_1LE0RD_0LC0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_1LE1RA_1RE0LD_0RC0RG_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_21 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1LE_0LE0RE_1RF0LC_0RA1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1RE_0RE0LE_1LF0RC_0LA1RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_22 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LA1LD_1RE0LB_1RA0RF_1LB0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RA1RD_1LE0RB_1LA0LF_1RB0RC_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_23 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LC1RD_0RB1LE_---0LF_1LG0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RC1LD_0LB1RE_---0RF_1RG0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1710_24 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RD_0LE1LE_1RF0LD_1RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0LD_0RE1RE_1LF0RD_1LA0LF_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
