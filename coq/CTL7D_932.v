(* CTL7D_932.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 932) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1LF_0RD1RF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1RF_0LD1LF_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1LF_0RD1RF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1RF_0LD1LF_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1LF_0RD1RF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1RF_0LD1LF_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LC_1RE1LD_1RF1LE_1RB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RC_1LE1RD_1LF1RE_1LB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RE_1RF0LG_0RC0RB_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LE_1LF0RG_0LC0LB_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1LE1RC_0LF0LE_1RF0RA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LG_1RE1LC_0RF0RE_1LF0LA_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LE_0RC1LB_1RF0LF_1RD1RG_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RE_0LC1RB_1LF0RF_1LD1LG_1RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LG_0LE0LD_1RE0RF_1LA1RF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RG_0RE0RD_1LE0LF_1RA1LF_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LG_0LE0LD_1RE0RF_1LA1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RG_0RE0RD_1LE0LF_1RA1LF_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1RF_0LE0LD_1RE1LA_0RA1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1LF_0RE0RD_1LE1RA_0LA1LG_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_12 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD0LB_1RE0LB_1RF0RE_0RG---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD0RB_1LE0RB_1LF0LE_0LG---_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_13 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LF_---1RE_1LF1RG_1LA0RE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD0RF_---1LE_1RF1LG_1RA0LE_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_14 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD1LA_0LE0RE_1RF1LD_0RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RB_1LD1RA_0RE0LE_1LF1RD_0LG---_0LC1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_15 : ~halts (TM_from_str "1RB1LC_0LA0LD_0RB1LA_1LE1RF_1RA1LG_0RC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_0LB1RA_1RE1LF_1LA1RG_0LC1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_16 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RE1RD_1RC1RF_0RB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RA_0LE1LD_1LC1LF_0LB1LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_17 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RG1RE_1LE0RF_---1RD_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RA_0LG1LE_1RE0LF_---1LD_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_18 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LE_0RE1RD_1LC1LF_1LG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RE_0LE1LD_1RC1RF_1RG0LC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_19 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LD1RE_1RA0LB_0RF0LE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RD1LE_1LA0RB_0LF0RE_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_20 : ~halts (TM_from_str "1RB1LC_0LA0LE_1LD---_0RE0RF_1RG1RD_1LA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RE_1RD---_0LE0LF_1LG1LD_1RA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_21 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1LB_1RA0RE_1RF0RC_1LA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RE_1LD1RB_1LA0LE_1LF0LC_1RA1LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_22 : ~halts (TM_from_str "1RB1LC_0LA0LF_0RD0LA_---1LE_1LA1RF_0RD1RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_0LD0RA_---1RE_1RA1LF_0LD1LG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_23 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD1RE_1RA0LB_0RF0LE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD1LE_1LA0RB_0LF0RE_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_932_24 : ~halts (TM_from_str "1RB1LC_0LA0LF_1LD1RE_1RE0LB_0RF0LE_0RG---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_1RD1LE_1LE0RB_0LF0RE_0LG---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
