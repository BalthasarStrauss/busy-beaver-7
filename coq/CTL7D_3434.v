(* CTL7D_3434.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3434) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_00 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LA1RD_1RG0RE_1LC1RC_1RA1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_1RA1LD_1LG0LE_1RC1LC_1LA1RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_01 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RA_1LE---_1RE1LC_1LG1LF_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD0LA_1RE---_1LE1RC_1RG1RF_0RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_02 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0RG_1LE0RG_---0LF_1LA0LA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0LG_1RE0LG_---0RF_1RA0RA_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD1RG_0RE---_1LF0RF_1LA0LA_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD1LG_0LE---_1RF0LF_1RA0RA_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RA0LD_1RE1LC_1LF0RF_1RG1LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LA0RD_1LE1RC_1RF0LF_1LG1RD_0LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_05 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RE1RD_1LF1RC_1LB0RG_1RA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LE1LD_1RF1LC_1RB0LG_1LA1RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_06 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_---1RE_1LF1RE_1LC0LG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_---1LE_1RF1LE_1RC0RG_1LC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_07 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD1RD_0RB1RE_1LF0RC_1RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD1LD_0LB1LE_1RF0LC_1LA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RF1LD_1RE---_1LB0RC_1LA0RG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LF1RD_1LE---_1RB0LC_1RA0LG_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0RB_1RE1LA_1RF1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---0LB_1LE1RA_1LF1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1RB_0RB0RA_1LF---_1LG0LC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1LB_0LB0LA_1RF---_1RG0RC_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RB1LA_1LE0RC_1LE1RA_0RG0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LB1RA_1RE0LC_1RE1LA_0LG0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA---_0LG0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LB1RA_1RA---_0RG0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF0LD_1LE1RF_1LC0LG_1LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF0RD_1RE1LF_1RC0RG_1RA0LB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LC1LD_1RB0LD_0RB1RA_1RD1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RC1RD_1LB0RD_0LB1LA_1LD1RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RC0RF_0LA1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LC0LF_0RA1RG_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_16 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_1RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_1LE1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_17 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LE0LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RA1LD_0RE1LG_1RD1LC_---0LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LA1RD_0LE1RG_1LD1RC_---0RE_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RA1RD_1LA0RE_1LF1RE_0LG0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1LA1LD_1RA0LE_1RF1LE_0RG0RC_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_20 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1RD_0RC1LB_0RG1LF_1LD1LA_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1LD_0LC1RB_0LG1RF_1RD1RA_1RF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_1RE0LE_0RB1LG_0RE1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA0RD_1LE0RE_0LB1RG_0LE1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_22 : ~halts (TM_from_str "1RB0LF_1LC1RF_---1LD_0LE1RD_0RA0LC_0RD0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_---1RD_0RE1LD_0LA0RC_0LD0LG_1RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_23 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LG1LD_0RE0LA_1RA0LE_1RD0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0RG1RD_0LE0RA_1LA0RE_1LD0RC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3434_24 : ~halts (TM_from_str "1RB0LF_1LC1RG_---1RD_0RA0LE_0LF1LE_1RD1LF_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---1LD_0LA0RE_0RF1RE_1LD1RF_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
