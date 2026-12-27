(* CTL7D_3056.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3056) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_00 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA1RD_1LE1LG_0LC0LE_0LG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RA1LD_1RE1RG_0RC0RE_0RG---_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_01 : ~halts (TM_from_str "1RB1RC_0LA1RD_1LD0RG_1RA0LE_1LD0LF_1RD1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LD_1RD0LG_1LA0RE_1RD0RF_1LD1RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_02 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0LF_1RA0LE_1RG0LD_---0RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0RF_1LA0RE_1LG0RD_---0LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_03 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RA_0LE0RB_---1LB_1LB1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LA_0RE0LB_---1RB_1RB1RG_0RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_04 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD0RA_1LE1LC_1LG1RF_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD0LA_1RE1RC_1RG1LF_1RD0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_05 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LB0LD_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1RB0RD_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_06 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LD_1LE0RE_1RF1RG_---0LA_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RD_1RE0LE_1LF1LG_---0RA_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_07 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD1RA_0RB1LE_1RA0LD_1RG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD1LA_0LB1RE_1LA0RD_1LG0LB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_08 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0LF_1RA0LE_1RG0LD_---0RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0RF_1LA0RE_1LG0RD_---0LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_09 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RF_1RA0LE_1RB0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LF_1LA0RE_1LB0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_10 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD0LC_0RE1LG_---1RF_0LG0RA_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB0LC_1RD0RC_0LE1RG_---1LF_0RG0LA_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RC0RA_1LE1RC_1LG1LF_1RE1LE_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LC0LA_1RE1LC_1RG1RF_1LE1RE_1RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_---0LD_1RA0RE_1LE0LF_0LG1LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_---0RD_1LA0LE_1RE0RF_0RG1RF_0LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LB_1RE1LG_0RA0LA_0LC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RB_1LE1RG_0LA0RA_0RC---_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RA0LF_1RG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LA0RF_1LG0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_15 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1RA_1LE0RC_1RF0LF_0RG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LA1LA_1RE0LC_1LF0RF_0LG0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_16 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RA0LB_1LB0RE_1RF1RA_---0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_0LA0RB_1RB0LE_1LF1LA_---0RG_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RG1RD_---1RE_1LF1RA_0LB0LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LG1LD_---1LE_1RF1LA_0RB0RF_0LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_18 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_1RC0LF_0RA1RA_1LE1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LE0RD_1LC0RF_0LA1LA_1RE1RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_19 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD1LB_1RE0LD_0LA0RF_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD1RB_1LE0RD_0RA0LF_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_20 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1RA_1LF0RD_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1LA_1RF0LD_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_21 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RA0LG_0RD1RF_1LC1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LA0RG_0LD1LF_1RC1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_22 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RE0LD_1LE1LD_1RF0LG_---0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_0LE0RD_1RE1RD_1LF0RG_---0LG_1LA1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_23 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RE1LD_1RE0LC_0LE1RF_1LC0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LE1RD_1LE0RC_0RE1LF_1RC0LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3056_24 : ~halts (TM_from_str "1RB1RE_1LC---_1RD0LC_1LA1RD_1LF0RA_1LC1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD0RC_1RA1LD_1RF0LA_1RC1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
