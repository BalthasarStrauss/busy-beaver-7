(* CTL7D_5831.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5831) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RA0LD_1LE0LE_1RB0LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LA0RD_1RE0RE_1LB0RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RA0LE_1LF---_1RA0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0LA0RE_1RF---_1LA0RG_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LD_1LE0RD_1LF0LG_1RA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RD_1RE0LD_1RF0RG_1LA0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_03 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LD0LB_0LE0LC_1RF1RG_1LA---_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1RD0RB_0RE0RC_1LF1LG_1RA---_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LE_1LF0LF_1LG0LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RE_1RF0RF_1RG0RC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1LG_1LF0LC_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1RG_1RF0RC_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_---0LF_1LB0LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RG0RD_1RA1RE_---0RF_1RB0RC_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LA1LE_1LA0LF_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RG0RD_1RA1RE_1RA0RF_1LA0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_08 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LG_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1RG_1RF---_0RC0RG_1RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_09 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_10 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LD_1LE0RG_1LF0RA_0LC0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RA0RD_1RE0LG_1RF0LA_0RC0RE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_11 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LD_1LE1LA_1LF0LG_0LC0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1RA0RD_1RE1RA_1RF0RG_0RC0RE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LF1LD_0RE1RB_1LA0LC_1LG---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RF1RD_0LE1LB_1RA0RC_1RG---_0RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1RG_1LF---_0LG0LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_---0RD_1RE1LG_1RF---_0RG0RE_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0LA_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0RA_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1LC_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1RC_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RG_1LF---_0LC0LE_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LG_1RF---_0RC0RE_1RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_17 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1RG_0LE0LD_1LF0RA_0RA1LD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_0LD1LG_0RE0RD_1RF0LA_0LA1RD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_18 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1RG_0LE0LD_1LF1LA_0RA1LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_0LD1LG_0RE0RD_1RF1RA_0LA1RD_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_19 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RG_1LF0LE_0RG0LD_1RC0RA_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LG_1RF0RE_0LG0RD_1LC0LA_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_20 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RF_1LB0LE_0RF0LD_1RC1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LF_1RB0RE_0LF0RD_1LC1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_21 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0LG_1LF0LE_0RB0LD_1RC1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD0RG_1RF0RE_0LB0RD_1LC1RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_22 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RF_1LB0LE_0RB0LD_0LA0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0LF_1RB0RE_0LB0RD_0RA0LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_23 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RE1LD_1LB0LD_1RF---_1RA0RF_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LG_1LE1RD_1RB0RD_1LF---_1LA0LF_0LC0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5831_24 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA0LD_1LE0LF_1LC0RG_0RG---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_0LA0RD_1RE0RF_1RC0LG_0LG---_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
