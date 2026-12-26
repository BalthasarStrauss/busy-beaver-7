(* CTL7D_1512.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1512) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_1RE0RF_1LA0LE_1RB---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LG_1LE0LF_1RA0RE_1LB---_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD1RG_0RF1LE_1LB0LC_0LB---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RD1LG_0LF1RE_1RB0RC_0RB---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_1RB0LA_1RC0LC_0RG---_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LF_1LB0RA_1LC0RC_0LG---_0RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0LF_1LE1RB_1RC1LA_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0RF_1RE1LB_1LC1RA_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_04 : ~halts (TM_from_str "1RB0LE_1RC0RE_0LD1RF_0LE1LD_1RA0LE_0RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_0RD1LF_0RE1RD_1LA0RE_0LG1LC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LA1LA_1LA0LA_0RD0RG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RA1RA_1RA0RA_0LD0LG_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RA_1LE1LE_1LA0LD_1LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LA_1RE1RE_1RA0RD_1RB1LG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RE_1LA0LA_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LE_1RA0RA_1LB0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA1RG_1LA0LA_1RB1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA1LG_1RA0RA_1LB1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LE0LA_1RA0LA_0RD0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_0RE0RA_1LA0RA_0LD0LD_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1LA1RE_1LD0RF_1LD0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1RA1LE_1RD0LF_1RD0LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LF_1LE---_1RF1LE_0RF0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RF_1RE---_1LF1RE_0LF0RG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LB_0LA1LD_0RG1LF_---0RD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RB_0RA1RD_0LG1RF_---0LD_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1RF_0LB1LB_0RD0RC_0RG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1LF_0RB1RB_0LD0LC_0LG1LE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_14 : ~halts (TM_from_str "1RB0LE_1RC1LD_0LB1LE_1RF0RC_1LC1RD_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0RB1RE_1LF0LC_1RC1LD_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_15 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1RB_1LA0LA_1RG1LF_0LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1LB_1RA0RA_1LG1RF_0RG0LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_16 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1LE1RB_1RF0LB_0LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1LG_1RE1LB_1LF0RB_0RB1RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_17 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RG_1LB0RE_0RF0LA_0LB---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LG_1RB0LE_0LF0RA_0RB---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LE0RD_0RF0LF_1LA1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1LD1LG_1RE0LD_0LF0RF_1RA1RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_19 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LA0LA_0RD0LA_0RD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RA0RA_0LD0RA_0LD0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_20 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_1LA0LA_1RA0LA_0RD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LF_1RA0RA_1LA0RA_0LD0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_21 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD1RF_1LA1LE_1RA0LD_0RG---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD1LF_1RA1RE_1LA0RD_0LG---_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_22 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA1RA_1RA0LF_1RA1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1LG_1RA1LA_1LA0RF_1LA1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_23 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_0LG1LF_1LE0RB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_0RG1RF_1RE0LB_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1512_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RG_1LA0LA_0LG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LG_1RA0RA_0RG---_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
