(* CTL7D_1311.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1311) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_00 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD0LE_1RE1RB_1LC1LB_0LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD0RE_1LE1LB_1RC1RB_0RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_01 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1LE0RD_1RF0LD_1RB0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1RE0LD_1LF0RD_1LB0LE_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_02 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD0RA_1RE1LF_1LD---_0RC0LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD0LA_1LE1RF_1RD---_0LC0RD_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_03 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD0RA_1RE1LF_1LD---_0RC0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD0LA_1LE1RF_1RD---_0LC0LG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_04 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RF_1LE1LF_0RA0LD_0LD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LF_1RE1RF_0LA0RD_0RD0LG_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_05 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RF_1LE1LF_0RA0RD_0LD0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LF_1RE1RF_0LA0LD_0RD0LG_---0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_06 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RG_1LE0LE_1RF0LD_1LE1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LG_1RE0RE_1LF0RD_1RE1RB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_07 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RG_1LE0LF_0RA0LD_1RD0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LG_1RE0RF_0LA0RD_1LD0RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_08 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RG_1LE0LF_0RA0LD_1RD0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LG_1RE0RF_0LA0RD_1LD0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_09 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RG_1LE1LB_1RD0LF_1LE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LG_1RE1RB_1LD0RF_1RE0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_10 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1LE_0LA---_1LF1RG_1LA1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1RE_0RA---_1RF1LG_1RA1RG_0RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_11 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD0LF_1LE1LG_1RA0LC_1RG0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD0RF_1RE1RG_1LA0RC_1LG0RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_12 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD0LG_0RE---_1LF0LE_1LG0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD0RG_0LE---_1RF0RE_1RG0RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_13 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD0LG_0RE---_1LF0LE_1LG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD0RG_0LE---_1RF0RE_1RG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_14 : ~halts (TM_from_str "1RB1RA_0RC0RD_0LD0RB_1RE0LE_0LF---_0LA1LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0RD0LB_1LE0RE_0RF---_0RA1RG_1LA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_15 : ~halts (TM_from_str "1RB1RA_0RC0RD_1RD1RB_1LE0LG_1RA0LF_0LG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_1LD1LB_1RE0RG_1LA0RF_0RG---_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_16 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD---_0LE1LD_1LF1LD_1LG0RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RD---_0RE1RD_1RF1RD_1RG0LA_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_17 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0RA_0LE1LD_1LF1LD_1LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RD0LA_0RE1RD_1RF1RD_1RG---_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_18 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0LB_1RB1LG_1LF1RA_0LD---_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0RB_1LB1RG_1RF1LA_0RD---_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_19 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0RA_1LE1LF_1RC0LD_1LG1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0LA_1RE1RF_1LC0RD_1RG1RE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_20 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1LE_1LB0LG_1RA1LF_0LE1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1RE_1RB0RG_1LA1RF_0RE1RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_21 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RF_1LE1RF_1RA0LD_1LG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1LF_1RE1LF_1LA0RD_1RG0LC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_22 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RG_1LB1LF_0RC1LF_0LE1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1LG_1RB1RF_0LC1RF_0RE1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_23 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD---_1LE0LG_1RF0LE_0RG0RA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1LD---_1RE0RG_1LF0RE_0LG0LA_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1311_24 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1RF_0LE1LE_1LB1LD_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1LD1LF_0RE1RE_1RB1RD_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
