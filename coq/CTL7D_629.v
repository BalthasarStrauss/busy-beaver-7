(* CTL7D_629.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 629) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_00 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0LF_1LE1LD_0RC0LC_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RD0RF_1RE1RD_0LC0RC_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_01 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---1LG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_02 : ~halts (TM_from_str "1RB0RD_1RC1RD_0RD1RG_1LE0RE_0LF1LF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_0LD1LG_1RE0LE_0RF1RF_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_03 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RF_1RG0LE_1LF1RE_0RE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RA1LF_1LG0RE_1RF1LE_0LE0RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_04 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD---_1LE1RA_0LF1LG_1LA1LE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD---_1RE1LA_0RF1RG_1RA1RE_0RC1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_05 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RD_1RA1LE_0LG0LF_1LB1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD0LD_1LA1RE_0RG0RF_1RB1RD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_06 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RF_1RA0LE_---0LF_1LG1LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD0LF_1LA0RE_---0RF_1RG1RB_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_07 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD0RG_1LE0RE_0LF1LF_1RA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD0LG_1RE0LE_0RF1RF_1LA0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_08 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LD1RE_1LF0LC_0RD0RA_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RD1LE_1RF0RC_0LD0LA_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_09 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD---_1LE1RA_0LF1LF_0RG0LE_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1LD---_1RE1LA_0RF1RF_0LG0RE_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_10 : ~halts (TM_from_str "1RB0RD_1RC1RD_1RD0LA_1LE0LG_0RC0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1LD0RA_1RE0RG_0LC0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_11 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD0LC_0RF1LB_0RG1LD_1LA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_0RD0RC_0LF1RB_0LG1RD_1RA---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_12 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD0LE_1RA1LC_1RD0LF_1LC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_0RD0RE_1LA1RC_1LD0RF_1RC1RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_13 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD0LE_1RA1LC_1RD0LF_1RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_0RD0RE_1LA1RC_1LD0RF_1LC1RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_14 : ~halts (TM_from_str "1RB0RD_1RC1RE_0LD0LF_1RB1LD_1RA1LC_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_0RD0RF_1LB1RD_1LA1RC_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_15 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LB_1LF0LE_1LF0RG_1LC0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RB_1RF0RE_1RF0LG_1RC0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_16 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LD_1LC1LD_---1RF_1LC0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RD_1RC1RD_---1LF_1RC0LG_1RG0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_17 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LG_1LG0RC_1RF1RD_1LD---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RG_1RG0LC_1LF1LD_1RD---_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_18 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA1LG_---1LC_0RG1LF_0RA0LC_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA1RG_---1RC_0LG1RF_0LA0RC_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_19 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD0LE_0RB0LC_1LC0RF_1RG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD0RE_0LB0RC_1RC0LF_1LG---_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_20 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD0LE_0RB0LC_1LC0RF_1RG---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD0RE_0LB0RC_1RC0LF_1LG---_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_21 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD0LE_0RB0LC_1LC0RF_1RG---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD0RE_0LB0RC_1RC0LF_1LG---_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_22 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_0RG1LB_1LF0LE_1LB0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_0LG1RB_1RF0RE_1RB0RB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_23 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_1RG1LB_1LF0LE_0LD1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_1LG1RB_1RF0RE_0RD1RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_629_24 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_1RG1LB_1LF0LE_0LD1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_1LG1RB_1RF0RE_0RD1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
