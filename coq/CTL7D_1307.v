(* CTL7D_1307.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1307) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_00 : ~halts (TM_from_str "1RB1RA_0LC0RC_0LE1LD_0LC1LD_1RF1LG_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_0RE1RD_0RC1RD_1LF1RG_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_01 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RF1RD_1LE0RA_1LB0LE_1RG---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_0LF1LD_1RE0LA_1RB0RE_1LG---_0LE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_02 : ~halts (TM_from_str "1RB1RA_0LC0RC_1LE1LD_0LC1LD_1LF0RA_1RE0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1RE1RD_0RC1RD_1RF0LA_1LE0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_03 : ~halts (TM_from_str "1RB1RA_0LC0RC_1LE1LD_0LC1LD_1LF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1RE1RD_0RC1RD_1RF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_04 : ~halts (TM_from_str "1RB1RA_0LC0RC_1LE1LD_0LC1LD_1RF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1RE1RD_0RC1RD_1LF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_05 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RD1LD_0LE0LB_1RF0LA_1RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LD1RD_0RE0RB_1LF0RA_1LG---_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_06 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RF0LD_1RE1LC_1LD1RA_0RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LF0RD_1LE1RC_1RD1LA_0LG0RF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_07 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RG1LD_1RE1LE_0LF0LD_0RF1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LG1RD_1LE1RE_0RF0RD_0LF1RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_08 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LD1LC_1LE1LC_1LF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0RD1RC_1RE1RC_1RF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_09 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LD1LC_1LE1LC_1RF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0RD1RC_1RE1RC_1LF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_10 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LF1LD_0RE1LC_---1RA_1RB1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0RF1RD_0LE1RC_---1LA_1LB1RG_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_11 : ~halts (TM_from_str "1RB1RA_0LC0RD_1LE1LD_0RE0LC_0RF1LC_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_1RE1RD_0LE0RC_0LF1RC_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_12 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LA1LD_0LC1LF_1RA0LG_---1LC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RA1RD_0RC1RF_1LA0RG_---1RC_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_13 : ~halts (TM_from_str "1RB1RA_0LC0RF_---0LD_1LE0RA_0LF0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_---0RD_1RE0LA_0RF0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_14 : ~halts (TM_from_str "1RB1RA_0LC0RF_---1LD_0LE1LE_0LF1LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_---1RD_0RE1RE_0RF1RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_15 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LG1LD_0LE1LC_1LF1LE_0RA1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_0RG1RD_0RE1RC_1RF1RE_0LA1RD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_16 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LA1LD_1LE0LE_1RF0LC_1LC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1RA1RD_1RE0RE_1LF0RC_1RC1LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_17 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RD1LC_1LE0LD_1LA0RD_---0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1LD1RC_1RE0RD_1RA0LD_---0LG_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_18 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RD1RC_1LE1LD_1LA0LE_1RC0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1LD1LC_1RE1RD_1RA0RE_1LC0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_19 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RD1RC_1LE1LD_1LA0LE_1RC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1LD1LC_1RE1RD_1RA0RE_1LC1LG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_20 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LC1LD_1LE1RF_1RA0LD_0RC0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_1RC1RD_1RE1LF_1LA0RD_0LC0RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_21 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_0RB1LE_1RG0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_0LB1RE_1LG0RF_1RE1RG_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_22 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_0RB1LE_1RG0LF_1LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_0LB1RE_1LG0RF_1RE1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_23 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_0RE1LF_0LB0RF_1RE0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_0LE1RF_0RB0LF_1LE0RG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1307_24 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_1LE1LG_1RF0LD_0LA0RE_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_1RE1RG_1LF0RD_0RA0LE_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
