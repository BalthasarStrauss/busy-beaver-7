(* CTL7D_340.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 340) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LC_1RE0RA_0LF1LD_1LC1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RC_1LE0LA_0RF1RD_1RC1RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1LC_1RE0RA_1LF---_0RD1LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1RC_1LE0LA_1RF---_0LD1RG_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_1RE0LE_1LA1LF_0LA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LB_1LE0RE_1RA1RF_0RA0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RC_1LE1RA_0RG1LF_1LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LC_1RE1LA_0LG1RF_1RD1RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1LE0LA_1LF0LC_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RA_1RE0RA_1RF0RC_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LC_1LE1LA_1LF0LG_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LD1RC_1RE1RA_1RF0RG_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_06 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RD0LC_0RE0RG_1LF1LA_0LA1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_1LD0RC_0LE0LG_1RF1RA_0RA1LC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_07 : ~halts (TM_from_str "1RB0LE_1LB1RC_---1RD_1RE0RA_1LF0RG_1LD1LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_---1LD_1LE0LA_1RF0LG_1RD1RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_08 : ~halts (TM_from_str "1RB0LE_1LC---_0RA1LD_0LE0LE_1LF0LD_1RG1RC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LA1RD_0RE0RE_1RF0RD_1LG1LC_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_09 : ~halts (TM_from_str "1RB0LE_1LC---_0RC1RD_1RF1LA_1RC0LD_1LG0RA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LC1LD_1LF1RA_1LC0RD_1RG0LA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_10 : ~halts (TM_from_str "1RB0LE_1LC---_0RC1RD_1RF1LA_1RC0LD_1LG0RA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LC1LD_1LF1RA_1LC0RD_1RG0LA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_11 : ~halts (TM_from_str "1RB0LE_1LC---_0RF0LD_1LE0LC_1RC1LE_0LE1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LF0RD_1RE0RC_1LC1RE_0RE1LG_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_12 : ~halts (TM_from_str "1RB0LE_1LC---_1LA1RD_1RF1RC_0RG0LD_0LF0LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RA1LD_1LF1LC_0LG0RD_0RF0RG_1LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_13 : ~halts (TM_from_str "1RB0LE_1LC---_1LB0RD_0RG1RE_1LF0RD_0LA0LE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RB0LD_0LG1LE_1RF0LD_0RA0RE_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_14 : ~halts (TM_from_str "1RB0LE_1LC---_1LB1RD_1RF1LE_1LD0LD_0RC1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RB1LD_1LF1RE_1RD0RD_0LC1LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_15 : ~halts (TM_from_str "1RB0LE_1LC---_1LC0RD_1RG1RE_1LF0RD_0LA0LE_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RC0LD_1LG1LE_1RF0LD_0RA0RE_0RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_16 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1LC_1LE1RA_1RF0LF_0RG1LA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1RC_1RE1LA_1LF0RF_0LG1RA_0RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_17 : ~halts (TM_from_str "1RB0LE_1LC---_1LE0RD_0RF0RB_1RA0LD_0LG1RF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RE0LD_0LF0LB_1LA0RD_0RG1LF_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_18 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG0LA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG0RA_0LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_19 : ~halts (TM_from_str "1RB0LE_1LC---_1LF1RD_0RC1LA_1RD0LD_1LG0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF1LD_0LC1RA_1LD0RD_1RG0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_20 : ~halts (TM_from_str "1RB0LE_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_21 : ~halts (TM_from_str "1RB0LE_1LC---_1RA1LD_1RE1LC_0RF0LD_0RG1LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LA1RD_1LE1RC_0LF0RD_0LG1RA_1LF1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_22 : ~halts (TM_from_str "1RB0LE_1LC---_1RD1RC_0RE0RA_1LF1LG_0LA0RG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LD1LC_0LE0LA_1RF1RG_0RA0LG_0RF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_23 : ~halts (TM_from_str "1RB0LE_1LC0LA_0LD1RD_1RB0RE_1LF0RG_1LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_0RD1LD_1LB0LE_1RF0LG_1RG---_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_340_24 : ~halts (TM_from_str "1RB0LE_1LC0LA_1RG0LD_1RA0RF_---0LD_1LB1RF_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_1LG0RD_1LA0LF_---0RD_1RB1LF_1LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
