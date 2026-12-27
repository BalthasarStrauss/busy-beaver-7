(* CTL7D_5488.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5488) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_00 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RC_1LE0RA_1LF---_1LA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB1LC_1RE0LA_1RF---_1RA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_01 : ~halts (TM_from_str "1RB0RD_0LC1RA_---1LD_0RB0LE_1LF1LE_0LA0LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_---1RD_0LB0RE_1RF1RE_0RA0RG_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_02 : ~halts (TM_from_str "1RB0RD_1LB0LC_0RD1LF_1RE0LA_1RA0RE_0RF0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_0LD1RF_1LE0RA_1LA0LE_0LF0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_03 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_0RF1LE_1LG0RA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_0LF1RE_1RG0LA_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_04 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_1LE0RF_0RD0RG_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_1RE0LF_0LD0LG_0LF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1RE0RF_1LA0RD_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1LE0LF_1RA0LD_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA1LB_---1RE_1RB1RF_0LD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA1RB_---1LE_1LB1LF_0RD1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA1LB_---1RE_1RB1RF_1RB1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA1RB_---1LE_1LB1LF_1LB1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RA0LB_1LE---_0RF0LA_0RG1RF_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0LA0RB_1RE---_0LF0RA_0LG1LF_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_09 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD---_0RE1RG_1LF1RD_0LB0LF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD---_0LE1LG_1RF1LD_0RB0RF_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_10 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LF_1RE1RC_1LD1RA_1LE1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD0RF_1LE1LC_1RD1LA_1RE1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_11 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_1LE1RC_0RC1LF_0LE1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0RE_1RE1LC_0LC1RF_0RE1RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_12 : ~halts (TM_from_str "1RB0RE_0RC0RD_1RD---_1LE0RG_1LG1LF_0LF1RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_1LD---_1RE0LG_1RG1RF_0RF1LA_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_13 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_1LE0RF_1LA0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_1RE0LF_1RA0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_14 : ~halts (TM_from_str "1RB0RE_0RC1RF_0LD0LE_1LE0LG_0RA0LC_1LC---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_0RD0RE_1RE0RG_0LA0RC_1RC---_1LG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_15 : ~halts (TM_from_str "1RB0RE_1LB1LC_0RD0LF_1RE1RD_0RB0LC_---1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_0LD0RF_1LE1LD_0LB0RC_---1RG_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_16 : ~halts (TM_from_str "1RB0RE_1LB1RC_1RA0LD_1LG1LE_0RB1LF_0LC1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1LC_1LA0RD_1RG1RE_0LB1RF_0RC1RD_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_17 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LD0LC_1LA1LB_0RF---_0RG1RF_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0RD0RC_1RA1RB_0LF---_0LG1LF_1RC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_18 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LD0LC_0RE0LD_0RB1RE_1RA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RD0RC_0LE0RD_0LB1LE_1LA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_19 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1LE1LG_0RA0LF_1RA0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1RE1RG_0LA0RF_1LA0RD_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_0RA1LF_0LE0LD_---0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RC_0LA1RF_0RE0RD_---0RG_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_21 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB0LD_1LB0LF_1LA0RE_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB0RD_1RB0RF_1RA0LE_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE1LD_0LC1RE_0RF1LG_0RA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE1RD_0RC1LE_0LF1RG_0LA0RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_23 : ~halts (TM_from_str "1RB0RE_1RC0LA_1LD1RA_0RC0LD_1LF1RG_0LA0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1RD1LA_0LC0RD_1RF1LG_0RA0RB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5488_24 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_1LE0LG_1RA1RC_1RE0LD_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_1RE0RG_1LA1LC_1LE0RD_0LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
