(* CTL7D_866.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 866) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LF_1LB0RA_0LG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RF_1RB0LA_0RG---_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_01 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1RG_0RD0RF_0RD---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1LG_0LD0LF_0LD---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_05 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0RB0LA_1RF1LC_1LD1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0LB0RA_1LF1RC_1RD1LG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_06 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE1LD_0RA0LG_0LD1RF_0RB0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE1RD_0LA0RG_0RD1LF_0LB0RF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_07 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE1LD_0RA1LG_0LD1RF_0RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE1RD_0LA1RG_0RD1LF_0LB0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_08 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF0LD_1LE0LG_0RF1LA_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RF0RD_1RE0RG_0LF1RA_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_09 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF0LD_1LE0LG_0RF1LE_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RF0RD_1RE0RG_0LF1RE_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_10 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF1LD_1LA---_1LC0RA_1LG0LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RF1RD_1RA---_1RC0LA_1RG0RC_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_11 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF1LD_1RA---_1LC0RA_1LG0LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RF1RD_1LA---_1RC0LA_1RG0RC_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_12 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RD0LC_1RD1LE_1LF1RE_0LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LD0RC_1LD1RE_1RF1LE_0RG0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_13 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RE0LD_1LE0LG_1RF1LA_1LF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LE0RD_1RE0RG_1LF1RA_1RF1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_14 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF0LD_1LA0LD_0LC0RG_1RA---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LF0RD_1RA0RD_0RC0LG_1LA---_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_15 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RF0LD_1LA1RE_0LC0RG_1RA---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LF0RD_1RA1LE_0RC0LG_1LA---_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_16 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RG1LD_1RA0LB_1RG1RF_1LD1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LG1RD_1LA0RB_1LG1LF_1RD1RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_17 : ~halts (TM_from_str "1RB1LA_1LC0RF_---1LD_1RE0LG_1RF1RF_1RG1RD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_---1RD_1LE0RG_1LF1LF_1LG1LD_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_18 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1LD_1LE0LB_0LF0LG_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RA1RD_1RE0RB_0RF0RG_0LA1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_19 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1LD_1RE1LG_---0RA_1LC1RD_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RA1RD_1LE1RG_---0LA_1RC1LD_0RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_20 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LA1LD_1RE1LG_---0RA_1LC1RD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RA1RD_1LE1RG_---0LA_1RC1LD_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_21 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LC_0LE0RB_1RE0RB_0RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RC_0RE0LB_1LE0LB_0LG1LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_22 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LC_0LE0RB_1RE0RB_0RG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RC_0RE0LB_1LE0LB_0LG1LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_23 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LC_1LE---_1RA1LG_0RC0RE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RC_1RE---_1LA1RG_0LC0LE_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_866_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_1RE0LA_1LB0RE_1RD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_1LE0RA_1RB0LE_1LD0RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
