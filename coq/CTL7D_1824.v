(* CTL7D_1824.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1824) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE1LD_0RB1LG_0LF1LE_1RD0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE1RD_0LB1RG_0RF1RE_1LD0RD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA1LD_0LC1LF_0RG1LD_0RG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LA1RD_0RC1RF_0LG1RD_0LG1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF0RF_0LC0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF0LF_0RC0RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LF0LD_0RE0RA_0LC0LB_1RD0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RF0RD_0LE0LA_0RC0RB_1LD0LE_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_04 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_1LE1LF_0RD1LG_1LG0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_1RE1RF_0LD1RG_1RG0RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_05 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RE1LD_0LB0RF_1RD1RE_---1RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LE1RD_0RB0LF_1LD1LE_---1LA_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_06 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RD0LB_---1RE_1RF0RC_1RG0RB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_0LD0RB_---1LE_1LF0LC_1LG0LB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE0LD_0LF0RD_1RF0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LA0RD_0RE0RD_0RF0LD_1LF0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0RC_0LE0RA_1RF0LF_0RB0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0LC_0RE0LA_1LF0RF_0LB0RC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_0RA0RD_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_0LA0LD_1LA0RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LE1LC_0RA0LC_1RE1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1RD_0RE1RC_0LA0RC_1LE1RG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_11 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LC_1RE1LD_0RA1RF_1LG0LC_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RC_1LE1RD_0LA1LF_1RG0RC_0LD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_12 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RD_1RA0LE_1LC0LF_0LB0LE_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LD_1LA0RE_1RC0RF_0RB0RE_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_13 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1RF_0LD0LE_1LG1LB_0RE---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD1LF_0RD0RE_1RG1RB_0LE---_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_14 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_1RC0LE_0LF0LD_1LC1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LA_1LC0RE_0RF0RD_1RC1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_15 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RE_1RA0LE_0RF0LD_0LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LE_1LA0RE_0LF0RD_0RC1LA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_16 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD---_1LE1LD_0LF0LE_1RG0LD_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD---_1RE1RD_0RF0RE_1LG0RD_1LG1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_17 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RA_---1LE_1RG1LF_1LA0LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LA_---1RE_1LG1RF_1RA0RC_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_18 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LA_0LF0LE_0LC1LE_0RA0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RA_0RF0RE_0RC1RE_0LA0RG_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_19 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD1RC_1LE0RA_0RG0LF_1LC0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1LD1LC_1RE0LA_0LG0RF_1RC0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_20 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD0LD_1RE1LG_1LF0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD0RD_1LE1RG_1RF0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_21 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1LE_1RA0RG_1RF0LC_0LE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1RE_1LA0LG_1LF0RC_0RE0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_22 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LD1LC_0RB1LE_1RF0LF_1LG0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RD1RC_0LB1RE_1LF0RF_1RG0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_23 : ~halts (TM_from_str "1RB1LA_0LC1LC_1RE1LD_0RB0LF_1LA0RC_1LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RC_1LE1RD_0LB0RF_1RA0LC_1RA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1824_24 : ~halts (TM_from_str "1RB1LA_0LC1RE_1RE1LD_1LC0LC_1LG1RF_0RE0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_1LE1RD_1RC0RC_1RG1LF_0LE0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
