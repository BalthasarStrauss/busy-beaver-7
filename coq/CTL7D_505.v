(* CTL7D_505.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 505) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RF_1LA1RE_0LA1LE_---1RB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LF_1RA1LE_0RA1RE_---1LB_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_1LE1RA_0RE1LF_1LG1RF_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_1RE1LA_0LE1RF_1RG1LF_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_1RE0RE_1RF0RC_1LA1RD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_1LE0LE_1LF0LC_1RA1LD_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RC_1RE1RB_0LF1LE_---1LA_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LC_1LE1LB_0RF1RE_---1RA_1RA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RC_1RE1RB_0LF1LE_---1LA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LC_1LE1LB_0RF1RE_---1RA_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_05 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RD_1LE1RB_1LB0LF_0RG1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LD_1RE1LB_1RB0RF_0LG1RA_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RF_0RE---_1LF0LC_1LB0RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LF_0LE---_1RF0RC_1RB0LG_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RG_1LE---_1LB0LF_0RD1LA_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LG_1RE---_1RB0RF_0LD1RA_1RE1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1LA_1RE---_0RF0RE_1LB0LB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1RA_1LE---_0LF0LE_1RB0RB_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1LC_1RE0LD_0LF0RD_---1LA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1RC_1LE0RD_0RF0LD_---1RA_1RD1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_10 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_0LE1RE_1LF---_1LA0LF_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_0RE1LE_1RF---_1RA0RF_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_1LA1LE_1LC1LF_1LC---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_1RA1RE_1RC1RF_1RC---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_0RD0RG_0LE1LG_1LF1LB_---0LD_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0LD0LG_0RE1RG_1RF1RB_---0RD_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_0LA0LE_1LC1LD_0LD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RF_0RA0RE_1RC1RD_0RD0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_0LA0LE_1RE1LD_1LC0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RF_0RA0RE_1LE1RD_1RC0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_15 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1LE1RD_1RD1LF_0LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_1RE1LD_1LD1RF_0RA0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_16 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_1LE1RD_1RD1LF_0LA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LA_1RE1LD_1LD1RF_0RA0RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_17 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD1RF_1RB1LE_1RC0LD_0RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD1LF_1LB1RE_1LC0RD_0LA1LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_18 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0LE_1LC0RG_1LA0RF_1RA---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0RE_1RC0LG_1RA0LF_1LA---_0RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_19 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RA_1LE1LF_---1RF_1RC1LA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0LA_1RE1RF_---1LF_1LC1RA_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_20 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0RA_1LE1RD_1RD1LF_0LA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0LA_1RE1LD_1LD1RF_0RA0RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_21 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LC1RD_0RE---_1LF0RF_0LG0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_0RC1LD_0LE---_1RF0LF_0RG0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_22 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1RA_1LE0RE_0LF---_1RB0LA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_0LD1LA_1RE0LE_0RF---_1LB0RA_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_23 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LC0RD_1RA0LE_1LF---_1LA0LB_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RC0LD_1LA0RE_1RF---_1RA0RB_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_505_24 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD1RC_---0LE_1RF1LE_0RA0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD1LC_---0RE_1LF1RE_0LA0LG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
