(* CTL7D_2196.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2196) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_00 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0RA_1LE1LC_0RE0LF_0LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0LA_1RE1RC_0LE0RF_0RG---_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_01 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1LE0LA_1LC0LG_0RA1RF_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LF0RD_1RE0RA_1RC0RG_0LA1LF_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_02 : ~halts (TM_from_str "1RB1RC_1LC---_1RE0LD_0LC1LF_0RC1RA_1RF1LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LE0RD_0RC1RF_0LC1LA_1LF1RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_03 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0RD_1LE1LD_1RA0LG_0RE1RC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF0LD_1RE1RD_1LA0RG_0LE1LC_1RE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_04 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LE0LD_0LB0LA_1RD0RD_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0RE0RD_0RB0RA_1LD0LD_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_05 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_1RA0LE_0RC1RF_1RE---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LD0RB_1LA0RE_0LC1LF_1LE---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_06 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RE1LD_0LC0RG_0RF---_1RB0RG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LE1RD_0RC0LG_0LF---_1LB0LG_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_07 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---1LG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_08 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_0RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_0LB1LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_09 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RD0LB_0RA0LA_0LF---_1LF0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LD0RB_0LA0RA_0RF---_1RF0RG_0LD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_10 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_1LD0LB_1RA1RF_0RG0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_1RD0RB_1LA1LF_0LG0LD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_11 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RF1LD_1LE1RF_0RA0RB_---1RE_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_0LF1RD_1RE1LF_0LA0LB_---1LE_0RB0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_12 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0LE0LC_1LB---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_0RE0RC_1RB---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1LB1RF_1RG0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1RB1LF_1LG0RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0LD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0RD0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_15 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_16 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1LC_0LE0LD_1RE0RF_1LB1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1RC_0RE0RD_1LE0LF_1RB1LG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_17 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_18 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD0LF_0LA1LE_0LC0LB_---0RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RD0RF_0RA1RE_0RC0RB_---0LG_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_19 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RA0LE_0RG0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LA0RE_0LG0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_20 : ~halts (TM_from_str "1RB1RD_0LB1RC_1RD---_1LE0RG_1RA0LF_1RB0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1LD---_1RE0LG_1LA0RF_1LB0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_21 : ~halts (TM_from_str "1RB1RD_0LC1LD_1LE0RD_1LB0RA_1LF1LB_0LG0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RD_1RE0LD_1RB0LA_1RF1RB_0RG0LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_22 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1RC1RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1LC1LE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_23 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RC_1RE1LG_1LF1RB_0LA0LF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1LD1LC_1LE1RG_1RF1LB_0RA0RF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2196_24 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD0LF_1RE1LF_1RF1LE_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1RD0RF_1LE1RF_1LF1RE_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
