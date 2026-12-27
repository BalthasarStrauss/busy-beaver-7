(* CTL7D_5848.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5848) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RB_1LE0RF_0LG0LA_0LG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0LB_1RE0LF_0RG0RA_0RG1RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_01 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD1RA_0LE1RG_1LF0RC_0RB1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD1LA_0RE1LG_1RF0LC_0LB1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE0LA_1RA0LG_1RE1LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE0RA_1LA0RG_1LE1RF_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD1LB_1LE1RF_0RF---_1LG0LF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD1RB_1RE1LF_0LF---_1RG0RF_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_---1RE_1RG0LC_0RG1LB_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_---1LE_1LG0RC_0LG1RB_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA---_0LG0LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LB_0LB1RA_1RA---_0RG0RD_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LA---_1LG0LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LB1RA_1RA---_1RG0RD_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0LA_1RB0RE_0LC1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0RA_1LB0LE_0RC1RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LB0LD_1LA0RC_0RC1RE_0RE1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RB0RD_1RA0LC_0LC1LE_0LE1RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_1RE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RB0LD_0RD1LA_1RA1RC_0RG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LB0RD_0LD1RA_1LA1LC_0LG1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0LD_1RE0LA_0RB0RA_1LG1LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_---0RD_1LE0RA_0LB0LA_1RG1RF_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_12 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_---0RB_0LA0LC_1RC1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0LD_---0LB_0RA0RC_1LC1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_13 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LG_1LE0LF_0RG0LD_0LE0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RG_1RE0RF_0LG0RD_0RE0LB_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1LF_1LE---_1RA0RG_0LE1LF_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1RF_1RE---_1LA0LG_0RE1RF_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD---_0RD1LE_1LF1LE_1LG1RF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD---_0LD1RE_1RF1RE_1RG1LF_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_16 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RB_0LB0LE_0RB0LD_1LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LB_0RB0RE_0LB0RD_1RA1RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_17 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RC_1LE1LG_0LE1RA_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LC_1RE1RG_0RE1LA_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_18 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD1LA_0RE---_1RF1RE_1LG1LE_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD1RA_0LE---_1LF1LE_1RG1RE_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_19 : ~halts (TM_from_str "1RB0LG_0RC0RD_0LD1LC_1RE1LD_1LF1RA_---1LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0RD1RC_1LE1RD_1RF1LA_---1RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_20 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE1LA_0LC1LF_1RF0RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1LB_1RE1RA_0RC1RF_1LF0LC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_21 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RB0LA_0LC0LF_1RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RE1RD_1LB0RA_0RC0RF_1LG0LA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_22 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_0RA1LE_---0LF_1RA1LA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LA0RD_0LA1RE_---0RF_1LA1RA_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_23 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RE1LD_0LC0LB_1RF---_0RA1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LE1RD_0RC0RB_1LF---_0LA1LA_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5848_24 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RE_1RE1RA_1LC0RF_1LG0LD_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LE_1LE1LA_1RC0LF_1RG0RD_0RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
