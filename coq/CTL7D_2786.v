(* CTL7D_2786.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2786) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RA1LD_0RE0LF_---1RC_1LC1LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LA1RD_0LE0RF_---1LC_1RC1RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LD1LB_1RE0RF_1RA0RG_0LB0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RD1RB_1LE0LF_1LA0LG_0RB0RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1RE0LB_0RG0RA_1LE1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD0RC_1LE0RB_0LG0LA_1RE1LC_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1LD_0RE1LB_0RG0LF_0LB---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RE1RD_0LE1RB_0LG0RF_0RB---_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_04 : ~halts (TM_from_str "1RB0RD_1LC1LB_0RA0LC_1RE0LD_0RF---_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_0LA0RC_1LE0RD_0LF---_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RF0LD_1LE0LC_1RA1LG_0RA---_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LF0RD_1RE0RC_1LA1RG_0LA---_1LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LG1LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_---0LD_1RE0LE_0RF1LC_1LG1RE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_---0RD_1LE0RE_0LF1RC_1RG1LE_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_1LB---_0LF0LF_1LB0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD0LA_1RB---_0RF0RF_1RB0RG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_10 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RA_1RE0LD_1RF---_1LB0RB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LA_1LE0RD_1LF---_1RB0LB_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_11 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD1RG_1RA0LE_0LD0LF_1LE1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD1LG_1LA0RE_0RD0RF_1RE1RE_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_12 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0RG_1LE1LD_1RA0LE_1RA1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0LG_1RE1RD_1LA0RE_1LA1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_13 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LD0RB_0LE0LC_1RF0LG_0RA1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_1RD0LB_0RE0RC_1LF0RG_0LA1RD_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_14 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD0LC_1RE0RA_0LF0RA_1RG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD0RC_1LE0LA_0RF0LA_1LG1RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_15 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LA0LE_1LC0RG_1RF1LC_0RB---_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RA0RE_1RC0LG_1LF1RC_0LB---_1LE0RF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_16 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RG_1RA0LE_1LD0LF_1RF1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LG_1LA0RE_1RD0RF_1LF1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_17 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LE_0LF0LC_1LD1RG_0RB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RE_0RF0RC_1RD1LG_0LB0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_18 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RA_1LE1LD_1RF0LG_---0RG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LA_1RE1RD_1LF0RG_---0LG_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_19 : ~halts (TM_from_str "1RB0RE_0LC---_1LG1LD_1RA0LC_1RF0RD_1LC0RC_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RG1RD_1LA0RC_1LF0LD_1RC0LC_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_20 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0LE_1RA1LC_1LF1RA_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0RE_1LA1RC_1RF1LA_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_21 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RA_1LE0LC_1RA0LD_0RG---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0LA_1RE0RC_1LA0RD_0LG---_0RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_22 : ~halts (TM_from_str "1RB0RE_0RC1LC_1LD0RA_0LE0LG_1RA1RF_0LD---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RC_1RD0LA_0RE0RG_1LA1LF_0RD---_0RC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_23 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0RA_0LE0RE_0LF0LC_1RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0LA_0RE0LE_0RF0RC_1LG0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2786_24 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF---_1LG1RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF---_1RG1LG_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
