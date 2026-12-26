(* CTL7D_1131.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1131) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_00 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_1LA---_0RG0LF_1LE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_1RA---_0LG0RF_1RE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_01 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_1LA0LG_0RD0LF_1LE1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_1RA0RG_0LD0RF_1RE1RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD---_1RG1RA_0LF0LF_1LD0LE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD---_1LG1LA_0RF0RF_1RD0RE_0LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LE_1RF0RA_0LC0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RE_1LF0LA_0RC0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_0RE0RA_0LA1RB_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RF_0LE0LA_0RA1LB_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0LF_1RB0LA_0LC---_0LG0RD_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0RF_1LB0RA_0RC---_0RG0LD_1RD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1LE0LE_1RF0LD_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD0LA_1RE0RE_1LF0RD_1LC0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RA_1LA0LD_0LF0LE_1RG0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LA_1RA0RD_0RF0RE_1LG0RC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LE_1LA1LB_---1LF_1RA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD0RE_1RA1RB_---1RF_1LA0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_09 : ~halts (TM_from_str "1RB1LE_1RC0RC_0LD0RF_1RB1LA_0LF1LD_1LG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_0RD0LF_1LB1RA_0RF1RD_1RG0RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_10 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LG_1RE1LA_0LF0RB_---1LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_0LD0RG_1LE1RA_0RF0LB_---1RG_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RA_0LF1LC_0LA1LA_1LB0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LA_0RF1RC_0RA1RA_1RB0RG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RA_0LF1LC_0LA1LA_1LG0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LA_0RF1RC_0RA1RA_1RG0RB_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RG_1LF1LA_0LF---_1RC0LD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0LG_1RF1RA_0RF---_1LC0RD_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_14 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_---1LA_1RF0LG_0LE0LF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_---1RA_1LF0RG_0RE0RF_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_15 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_1LF1LA_1LC1LG_0RC0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_1RF1RA_1RC1RG_0LC0LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_16 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_1RG1LA_1RF0LD_0LE0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_1LG1RA_1LF0RD_0RE0RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_17 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RF_1LA0LD_1LC0LB_1RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LF_1RA0RD_1RC0RB_1LC1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_18 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0RD_1RE0LA_0LF1LA_1RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD0LD_1LE0RA_0RF1RA_1LG1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_19 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0RE_1LE1RG_0LF1LF_0RA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD0LE_1RE1LG_0RF1RF_0LA1RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_20 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD0RG_1RE0LA_0LF1LA_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD0LG_1LE0RA_0RF1RA_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_21 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RB_1LA0RE_0RF0LA_1LF0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1LB_1RA0LE_0LF0RA_1RF0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_22 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RC_1RE0LA_0LF1LA_1RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1LC_1LE0RA_0RF1RA_1LG1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_23 : ~halts (TM_from_str "1RB1LE_1RC0RC_1RD1RG_0LA1LD_1RB1LF_0LA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1LD1LG_0RA1RD_1LB1RF_0RA0RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1131_24 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LC1LD_0RA1LE_1RF0LG_---0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RC1RD_0LA1RE_1LF0RG_---0LE_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
