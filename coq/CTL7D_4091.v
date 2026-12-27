(* CTL7D_4091.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4091) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_00 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE0LE_1RB0LF_1RB0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_1RE0RE_1LB0RF_1LB0RG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LA_1RC1RE_0LF---_0RC0LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LA1RA_1LC1LE_0RF---_0LC0RG_1RF1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LC_1RD0LB_1RE0RA_1LF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RC_1LD0RB_1LE0LA_1RF0RG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE0LG_1LF0RE_1RA0LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE0RG_1RF0LE_1LA0RE_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE1LD_0LC0RF_0RA---_0LC0LD_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE1RD_0RC0LF_0LA---_0RC0RD_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1RA1RB_0LG0LA_1RA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_1LA1LB_0RG0RA_1LA0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_06 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0LC_0LE0LB_1RD1LA_1LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD0RC_0RE0RB_1LD1RA_1RB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_07 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RB1LD_1LE1LB_0RF---_0LF1RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LB1RD_1RE1RB_0LF---_0RF1LG_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0LE1LG_1RF---_1RA0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE1RG_1LF---_1LA0LG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0LG---_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0RG---_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC1LG_1RA1LC_1RE1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC1RG_1LA1RC_1LE1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_12 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RC0LD_1LE1LC_0LF0LE_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LC0RD_1RE1RC_0RF0RE_1LA0LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_13 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LC_1RC0LB_0RD---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA1RD_0LE0RC_1LC0RB_0LD---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_15 : ~halts (TM_from_str "1RB0RF_1RC0LB_0RD---_1LE0LB_1LF1LG_1RA0LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0LD---_1RE0RB_1RF1RG_1LA0RE_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_16 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RA_0LE0LD_1RE1LC_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LA_0RE0RD_1LE1RC_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_17 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_0RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_18 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1RA_1LE0LD_1LB1LE_1RA1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD1LA_1RE0RD_1RB1RE_1LA1RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_19 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LC_1RF1LE_---0LA_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1RC_1LF1RE_---0RA_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_20 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RA_1LF1LA_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_0LD1RD_1LE1LA_1RF1RA_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_21 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LC_1LE1LD_1RA0LE_---1LA_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RC_1RE1RD_1LA0RE_---1RA_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_22 : ~halts (TM_from_str "1RB0RG_0LC---_1LE0LD_0LE1LC_1RF0RD_1LD1RA_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE0RD_0RE1RC_1LF0LD_1RD1LA_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_23 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE0LD_1RC0RE_1LB0RF_1RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE0RD_1LC0LE_1RB0LF_1LA0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4091_24 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LA1LB_1RE1RF_---1RB_1LC1RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_1RA1RB_1LE1LF_---1LB_1RC1LA_1RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
