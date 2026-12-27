(* CTL7D_5891.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5891) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_00 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LE_0LA1LC_0RF0LG_1LC1RF_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1RE_0RA1RC_0LF0RG_1RC1LF_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_01 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LB_0LE1RC_---1LF_1LG0RC_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD0RB_0RE1LC_---1RF_1RG0LC_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_02 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0LA1LB_1LF1LG_0LA---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD1LC_0RA1RB_1RF1RG_0RA---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_03 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LD0RA_0LD0LE_0LF1RA_0LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RD0LA_0RD0RE_0RF1LA_0RG---_1LG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_04 : ~halts (TM_from_str "1RB0RB_0RC1LB_1RD0LF_1LE1RC_---1RC_0LA1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RB_1LD0RF_1RE1LC_---1LC_0RA1RG_0RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_05 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_0LG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RE1LC_0RA1RF_0RG1RB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LF_---0LA_0LA1LG_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RE0RF_---0RA_0RA1RG_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0RE1RC_1RF---_1LA1LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_0LE1LC_1LF---_1RA1RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_08 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0LA1LC_1LG1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LD_0RA1RC_1RG1RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_09 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0RA1LC_0LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LD_0LA1RC_0RG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD0RD_0LE1RE_1RB0LF_1LE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD0LD_0RE1LE_1LB0RF_1RE1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_11 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LB1RD_1LE1LD_0RA0LF_1LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RB1LD_1RE1RD_0LA0RF_1RD0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_12 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD0LC_1LE1LG_1LF1LC_0RD---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD0RC_1RE1RG_1RF1RC_0LD---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_13 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RC1LE_0LG0LF_1LA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_0LC1RE_0RG0RF_1RA0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_14 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_1LG0LF_0RC0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_1RA1RE_1RG0RF_0LC0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_15 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LD0RD_1LE1RD_---1LF_1LA0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RD0LD_1RE1LD_---1RF_1RA0RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_16 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LA1LD_1LE1RA_0LF---_1LG0LF_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RA1RD_1RE1LA_0RF---_1RG0RF_1RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_17 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LF1LD_1LA1LF_1LB0RA_1LG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RF1RD_1RA1RF_1RB0LA_1RG0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LF1LD_0RA0LB_1RA1RE_0LG0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RF1RD_0LA0RB_1LA1LE_0RG0RF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LF1LD_1LE0LC_1LF0LG_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RF1RD_1RE0RC_1RF0RG_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_20 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LG_0RF0RC_1LB---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RG_0LF0LC_1RB---_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_21 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LG0RD_0LB1LE_1LA---_1LC0RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RG0LD_0RB1RE_1RA---_1RC0LG_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_22 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD1RB_1RF1LE_1LF1LD_1RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD1LB_1LF1RE_1RF1RD_1LG0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_23 : ~halts (TM_from_str "1RB0RB_1RC0LG_0LD1RA_0RE1LE_0LF1LB_0RD0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_0RD1LA_0LE1RE_0RF1RB_0LD0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5891_24 : ~halts (TM_from_str "1RB0RB_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RA1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LA1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
