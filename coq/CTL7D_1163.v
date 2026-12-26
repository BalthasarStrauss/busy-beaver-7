(* CTL7D_1163.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1163) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_00 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD1LC_1RD1LE_---1LA_1RB1RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RD1RC_1LD1RE_---1RA_1LB1LA_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_01 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RF_1LE1RA_1LF0LB_0RD0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_0RD1LF_1RE1LA_1RF0RB_0LD0LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD0RF_1LE1LD_1LF0LD_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD0LF_1RE1RD_1RF0RD_1LA0RC_---0LF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RA_1LE---_1LG1LF_1LB1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0LA_1RE---_1RG1RF_1RB1RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_04 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD---_1LE0LE_1RG1LF_0LD1RA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD---_1RE0RE_1LG1RF_0RD1LA_1LD0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_05 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD---_1LB0RF_0LB1LG_1LG0RA_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD---_1RB0LF_0RB1RG_1RG0LA_0RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_06 : ~halts (TM_from_str "1RB0RG_1LC---_0LE1LD_0LC0LF_1RA0LF_1LE0RD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RE1RD_0RC0RF_1LA0RF_1RE0LD_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1RE0LC_0RF0RA_0LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF0RD_1LE0RC_0LF0LA_0RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LF1LA_1RC1RE_0LB---_1LE1RD_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0RF1RA_1LC1LE_0RB---_1RE1LD_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0RD_1LB1LD_0LF1RF_---1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE0LD_1RB1RD_0RF1LF_---1LA_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_10 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LG1LD_0RB1LA_0RF---_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1RG1RD_0LB1RA_0LF---_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LB_0LE0LF_1RF1LB_0LB---_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RB_0RE0RF_1LF1RB_0RB---_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0RE0LE_0LF0LC_1RD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LA0RD_0LE0RE_0RF0RC_1LD0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_---0LD_1LA0LF_1LF1RA_1LG1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_---0RD_1RA0RF_1RF1LA_1RG1RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD1LC_0RE0LD_1RF0LB_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD1RC_0LE0RD_1LF0RB_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_1RE0LE_1LA1LD_1RA1LF_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_1LE0RE_1RA1RD_1LA1RF_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LC_0LE0LB_0RA1RG_---0RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RC_0RE0RB_0LA1LG_---0LA_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0LC1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0RC1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_18 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LG1LD_0LE---_0LF0LG_1LG0RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RG1RD_0RE---_0RF0RG_1RG0LA_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_19 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1LD_0LB1LD_1RF1LB_---0RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1RD_0RB1RD_1LF1RB_---0LA_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_20 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1LD_0LB1LD_1RF1RB_---0RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1RD_0RB1RD_1LF1LB_---0LA_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_21 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0LD_1RC0LF_0RA1RA_1RD1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0RD_1LC0RF_0LA1LA_1LD1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_23 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1163_24 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB1LC_1RA1RF_0RA---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB1RC_1LA1LF_0LA---_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
