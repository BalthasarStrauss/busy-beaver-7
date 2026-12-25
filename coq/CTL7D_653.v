(* CTL7D_653.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 653) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_00 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RD0LB_0LF0LA_1RA1RF_0RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LD0RB_0RF0RA_1LA1LF_0LG0RD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_01 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RF0LD_1RA0LB_1RF---_0RG1RC_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LF0RD_1LA0RB_1LF---_0LG1LC_0RA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_02 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RF1RB_1RF1LE_1LD0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1LF1LB_1LF1RE_1RD0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LD0LD_1LA0LC_1RF1RA_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0RD0RD_1RA0RC_1LF1LA_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LB_1RB1RE_1LB1RF_---0RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RB_1LB1LE_1RB1LF_---0LG_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_05 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA1LD_1LB0LB_1RC0RF_0RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA1RD_1RB0RB_1LC0LF_0LG0LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_06 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD1LB_1LF1RA_1LG1RD_---0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD1RB_1RF1LA_1RG1LD_---0RG_1RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_07 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LB_0RE0RA_1RA0LB_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RB_0LE0LA_1LA0RB_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_08 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RD0LB_1LE1RC_1RB1RG_0LC1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0LD0RB_1RE1LC_1LB1LG_0RC1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_09 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RD0LB_1RA1LE_0RF---_1LG1RC_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0LD0RB_1LA1RE_0LF---_1RG1LC_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_10 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RF0LD_1LE1LG_0RB0LB_1LC1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0LF0RD_1RE1RG_0LB0RB_1RC1LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_11 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LB0LD_1LE0LG_0RB1LE_1RA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RB0RD_1RE0RG_0LB1RE_1LA1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_12 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LB0LD_1LE0LG_0RB1LF_1RA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RB0RD_1RE0RG_0LB1RF_1LA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_13 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA1LG_1RE0RA_0RE0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RB_1LA1RG_1LE0LA_0LE0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD1LC_1RE0LB_1LB1RA_0LG1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD1RC_1LE0RB_1RB1LA_0RG1RA_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_15 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LB1LE_1LD1RA_0LG1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_1RB1RE_1RD1LA_0RG1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_16 : ~halts (TM_from_str "1RB0RE_1LC1LG_---0LD_1LE1LD_1RA0LF_1RE0LC_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_---0RD_1RE1RD_1LA0RF_1LE0RC_0RA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_17 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD0RD_1LE1LB_0RF0LB_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD0LD_1RE1RB_0LF0RB_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_18 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LC_1LE0LA_0RF0LB_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RC_1RE0RA_0LF0RB_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_19 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LC_1LE1LB_0RF0LB_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RC_1RE1RB_0LF0RB_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_20 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_0LA0RC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_0RA0LC_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_21 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LF0LD_1RE0LB_1RA---_1LG0LA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RF0RD_1LE0RB_1LA---_1RG0RA_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_22 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA1LD_0LB0LD_1RE1RF_---0RA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LA1RD_0RB0RD_1LE1LF_---0LA_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_23 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RD0LB_1LE1RC_1RF---_0RC0RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LD0RB_1RE1LC_1LF---_0LC0LA_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_653_24 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LB1LD_1RA0LF_1RD1RE_---0RG_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RB1RD_1LA0RF_1LD1LE_---0LG_0RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
