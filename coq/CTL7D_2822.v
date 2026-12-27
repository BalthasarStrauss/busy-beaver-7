(* CTL7D_2822.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2822) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_00 : ~halts (TM_from_str "1RB0RD_1LC---_1LE0RD_0LE1LD_1RF0LG_0RC1LD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE0LD_0RE1RD_1LF0RG_0LC1RD_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_01 : ~halts (TM_from_str "1RB0RD_1LC---_1LG1LD_1RE0RE_0RF1LE_1RG0LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RG1RD_1LE0LE_0LF1RE_1LG0RB_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA1LD_1LE0LG_1LF1LB_0RE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LA1RD_1RE0RG_1RF1RB_0LE0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_03 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1RA0LG_0RF1LA_0LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1LA0RG_0LF1RA_0RG---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_04 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1RA0LG_0RF1LA_0RG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1LA0RG_0LF1RA_0LG---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE0RG_0LC0LB_0RC1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE0LG_0RC0RB_0LC1LD_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RF1LD_1RE0LC_---0RC_1LG0RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LF1RD_1LE0RC_---0LC_1RG0LA_1RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_07 : ~halts (TM_from_str "1RB0RD_1LC1LC_0RE1LD_1LC0LB_---1LF_1RF1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_0LE1RD_1RC0RB_---1RF_1LF1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_08 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1RE0LB_1LA1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1LE0RB_1RA1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_09 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD0LD_1RA0LC_0LB1RF_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD0RD_1LA0RC_0RB1LF_1LD0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LC_1LE1RA_1RA0LG_0RA---_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RC_1RE1LA_1LA0RG_0LA---_0RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_11 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RG_1RA1LE_0LG0LF_1LE0LE_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RD1LG_1LA1RE_0RG0RF_1RE0RE_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_12 : ~halts (TM_from_str "1RB0RD_1RC---_1LA0LC_1LE0LE_1RF0LD_0RG1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RA0RC_1RE0RE_1LF0RD_0LG1RG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_13 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_0LA0LE_1LG1RF_0RE1RC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_0RA0RE_1RG1LF_0LE1LC_0RD1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_14 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD0LG_---0LE_0LF0LB_1RF0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD0RG_---0RE_0RF0RB_1LF0LG_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_15 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0RA_0RA1LE_0LA0LF_0LB1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0LA_0LA1RE_0RA0RF_0RB1RG_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_16 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RB_1RE---_1RF0RA_1LG0RE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RA0LB_1LE---_1LF0LA_1RG0LE_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_17 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA---_1LE0LF_1LD1RG_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA---_1RE0RF_1RD1LG_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_18 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0LE_1RA0LC_1LA1LC_1RG---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0RE_1LA0RC_1RA1RC_1LG---_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_19 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_1RA0LE_1LD0LD_1RB0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LF_1LA0RE_1RD0RD_1LB0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_20 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LB_1RA1RE_1RC0LF_---1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RB_1LA1LE_1LC0RF_---1RG_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_21 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_1RG1LB_1LF0LE_1LB0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_1LG1RB_1RF0RE_1RB0RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_22 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0LE_1RA0LC_1RE1LC_0RG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0RE_1LA0RC_1LE1RC_0LG---_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_23 : ~halts (TM_from_str "1RB0RD_1RC1RG_0RD0RF_1LD1LE_0LA0LE_1RA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0LD0LF_1RD1RE_0RA0RE_1LA0LA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2822_24 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LE_1LC1RG_0RF0LF_0LD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RE_1RC1LG_0LF0RF_0RD0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
