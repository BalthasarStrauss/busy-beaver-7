(* CTL7D_5702.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5702) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_00 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RF_0LF1RA_1LD0LA_0RB0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1LF_0RF1LA_1RD0RA_0LB0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_01 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LE1RA_1RF1LE_---0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RE1LA_1LF1RE_---0RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_02 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD1LA_1LE0RA_0LF0RC_1LG---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD1RA_1RE0LA_0RF0LC_1RG---_0RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_03 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE1RD_0RA0LG_1LD1RA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1RE1LD_0LA0RG_1RD1LA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_04 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RC1LD_1RE0LD_1RG0LA_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0LC1RD_1LE0RD_1LG0RA_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1LD_0RB1LE_0LA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RC0RD_1LA1RD_0LB1RE_0RA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_06 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB1LD_0LD1RA_1LE0RA_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RB1RD_0RD1LA_1RE0LA_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_07 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LE_0LD1RA_1LB0RA_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RE_0RD1LA_1RB0LA_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_08 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD0RG_0LB0LE_1LB1LF_1RA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1LD0LG_0RB0RE_1RB1RF_1LA1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_09 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD---_1LE1LG_1RF0LD_1RA0LB_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RF_1LD---_1RE1RG_1LF0RD_1LA0RB_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_10 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0RD_1LF1LE_1LB0RE_0RG---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0LD_1RF1RE_1RB0LE_0LG---_0RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD0LB_0RG0RE_1RF---_0LF1RD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD0RB_0LG0LE_1LF---_0RF1LD_1LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_12 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RE1LD_1LE1LB_1LF0RA_0RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0LE1RD_1RE1RB_1RF0LA_0LA1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_13 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RB1LB_1LG1LE_0RA1RF_1RE0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LB1RB_1RG1RE_0LA1LF_1LE0RC_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RB0LE_1LF---_1RB0LG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LB0RE_1RF---_1LB0RG_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE1LG_0LB1LB_1RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE1RG_0RB1RB_1LG1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_16 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_0RE1LC_0RA---_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_0LE1RC_0LA---_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_17 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE1LD_1LB0LD_0RA---_0RD1RF_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE1RD_1RB0RD_0LA---_0LD1LF_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_1LE1LG_0RF1LD_1LA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_1RE1RG_0LF1RD_1RA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LE1LG_1LF---_1LA0RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RE1RG_1RF---_1RA0LA_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_20 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_0LE0LB_0RC0LD_1LG0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_0LA0RD_0RE0RB_0LC0RD_1RG0LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_21 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_0RG1LE_0LE1RA_0RB0RC_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_0LG1RE_0RE1LA_0LB0LC_1RG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_22 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LC0LD_0LD1RA_1LE0RA_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RC0RD_0RD1LA_1RE0LA_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_23 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_0RE0RF_1LB1LC_1LF0RA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_0LE0LF_1RB1RC_1RF0LA_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5702_24 : ~halts (TM_from_str "1RB0RG_0LC1LD_---1LD_1RE0LB_1LG0RF_0RG1RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_---1RD_1LE0RB_1RG0LF_0LG1LF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
