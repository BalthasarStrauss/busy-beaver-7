(* CTL7D_112.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 112) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RB_0RE1LD_1RG0LF_1RA1LE_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RD1LB_0LE1RD_1LG0RF_1LA1RE_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_05 : ~halts (TM_from_str "1RB0RE_0RC1RB_0LD1RF_1LE---_0RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0RD1LF_1RE---_0LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_06 : ~halts (TM_from_str "1RB0RE_0RC1RB_0LD1RF_1LE---_1RA0LF_1LG0RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0RD1LF_1RE---_1LA0RF_1RG0LC_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_07 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_08 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_09 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_10 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_11 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_12 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_13 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RD0RC_1RE1RB_1LF1LG_---0LA_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_14 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_22 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_23 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_112_24 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RA1RD_1RE0RC_1LA0RF_1RE0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
