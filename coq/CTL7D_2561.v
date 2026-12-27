(* CTL7D_2561.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2561) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RF_1LE0LA_1LA0LD_0RG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0LD0LF_1RE0RA_1RA0RD_0LG---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1RE0LB_1LA0LF_0LD0RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LG_1LE0RB_1RA0RF_0RD0LF_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0LF_0LE0RF_1LC0LA_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0RF_0RE0LF_1RC0RA_1LB1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LG_1LA1RA_1LB0LD_1RC1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD1RG_1RA1LA_1RB0RD_1LC1RD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1LF_1LA0RB_1LF---_1RG1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1RF_1RA0LB_1RF---_1LG1RC_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LB_1LE0RB_0LF1LD_0LA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RB_1RE0LB_0RF1RD_0RA0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LC_1LE1RA_1RD0LF_1LD1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RC_1RE1LA_1LD0RF_1RD1RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1RB_0RE0RG_1LF1LA_0LA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1LB_0LE0LG_1RF1RA_0RA0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_0RD1RE_1RE1LB_0RF1LG_1LA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_0LD1LE_1LE1RB_0LF1RG_1RA0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_09 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_1RA0LG_1RD0RF_1RC---_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LE_1LA0RG_1LD0LF_1LC---_0RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA---_1LE0RF_0LA1LA_1RG1RF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA---_1RE0LF_0RA1RA_1LG1LF_0LA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1LA_1LE1RB_---0LF_0LG0LB_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD1RA_1RE1LB_---0RF_0RG0RB_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_12 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1LA_1LB0LG_0RA0LF_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LE_1RD1RA_1RB0RG_0LA0RF_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RG_1LA0LA_1LD0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RA0LG_1RA0RA_1RD0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LD0LE_1LA0LA_1LF0RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD---_1RD0RE_1RA0RA_1RF0LG_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_15 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD---_1LE1RA_0LF0RE_1LA0RD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD---_1RE1LA_0RF0LE_1RA0LD_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_16 : ~halts (TM_from_str "1RB0LE_1LB0RC_---1LD_1LE1LF_1RD0LA_1RA1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_---1RD_1RE1RF_1LD0RA_1LA1LG_0LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_17 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RG1RD_1LE1RB_0LA1LF_1LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LG1LD_1RE1LB_0RA1RF_1RE0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_18 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1RD_1LG1LA_0RC1RE_---1RD_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1LD_1RG1RA_0LC1LE_---1LD_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_19 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RF1LD_1RD1LE_0RC0LC_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LF1RD_1LD1RE_0LC0RC_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_20 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_0RF0RG_0LC0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_0LF0LG_0RC0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_21 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RD1LA_1RG1RE_1RF1LA_0RD0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LD1RA_1LG1LE_1LF1RA_0LD0RB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_22 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RF0LD_1LE1LB_1RC1LA_0RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0LF0RD_1RE1RB_1LC1RA_0LG1LE_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2561_24 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RC1LD_1LE0RF_1RD0LB_0LA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0LC1RD_1RE0LF_1LD0RB_0RA0LE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
