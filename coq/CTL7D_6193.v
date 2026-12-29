(* CTL7D_6193.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6193) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LF0LD_1RE0RD_0RA0LG_0LC1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RF0RD_1LE0LD_0LA0RG_0RC1RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LC_1RG1RE_0LF0LC_---1RA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_0LD1RC_1LG1LE_0RF0RC_---1LA_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_02 : ~halts (TM_from_str "1RB1LC_0LB1RC_1RD0LE_0RE1LG_0RF0RD_1LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB1LC_1LD0RE_0LE1RG_0LF0LD_1RB---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_03 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE1RG_0RD0LF_0RE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0RB_1RE1LG_0LD0RF_0LE0RE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_04 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0LG_0RB0LE_1LA1LF_0LC---_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0RG_0LB0RE_1RA1RF_0RC---_0LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_05 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_0RB0LE_1LA0LF_1RG---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_0LB0RE_1RA0RF_1LG---_1RG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_06 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RG_0RB0LE_1LA1LF_0LC---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LG_0LB0RE_1RA1RF_0RC---_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_07 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD1RE_1LF0LC_0LF0RB_1LG0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD1LE_1RF0RC_0RF0LB_1RG0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_1RD0RF_1LE0RC_1RA0LF_1LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1LD0LF_1RE0LC_1LA0RF_1RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LG1LD_0LE0LD_0RA1LB_0RD1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RG1RD_0RE0RD_0LA1RB_0LD1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_10 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_0LG0LC_1RF0RB_1LD0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LE1RA_0RG0RC_1LF0LB_1RD0LC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_11 : ~halts (TM_from_str "1RB1LE_0LC0RC_0LD0RD_1LA1RD_0LF1LG_1RG---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_0RD0LD_1RA1LD_0RF1RG_1LG---_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_12 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE0LF_1LB0RG_0LA1LF_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE0RF_1RB0LG_0RA1RF_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF1LD_1LG0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF1RD_1RG0RD_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_0RG0RA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_15 : ~halts (TM_from_str "1RB1LE_1LC---_1LG1RD_0LD1RE_0RF0RE_1LD1LB_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1RG1LD_0RD1LE_0LF0LE_1RD1RB_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RG1LD_1LE---_1RB0LF_1LG0LA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LG1RD_1RE---_1LB0RF_1RG0RA_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_17 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RB_1LD0LE_0LF1LA_1RG---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LB_1RD0RE_0RF1RA_1LG---_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_18 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LG_0LD1RA_0RF0RB_0RC1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1RG_0RD1LA_0LF0LB_0LC1RB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_19 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RG_1LE0LD_0RB1LD_1RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LG_1RE0RD_0LB1RD_1LA1LF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_20 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LG_1LA1RB_---0LF_0RG1LF_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0RG_1RA1LB_---0RF_0LG1RF_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_21 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD1LG_0LD1RA_1LE1RC_0RB0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD1RG_0RD1LA_1RE1LC_0LB0LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_22 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LE_1RE0RB_1LF1RE_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RE_1LE0LB_1RF1LE_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_23 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RE_0LD1RE_1RF---_0RB0RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1RD1LE_0RD1LE_1LF---_0LB0LG_0LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6193_24 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB0LD_1LA1LE_0LF---_1LC0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LB0RD_1RA1RE_0RF---_1RC0LG_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
