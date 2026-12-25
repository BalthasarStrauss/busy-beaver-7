(* CTL7D_698.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 698) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_00 : ~halts (TM_from_str "1RB0RF_1LB0RC_1RA1LD_0LC0LE_1LC1LG_0RB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1LA1RD_0RC0RE_1RC1RG_0LB0RD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_01 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD1RE_1LA1LD_1RG0RA_1RE0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD1LE_1RA1RD_1LG0LA_1LE0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_02 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0RD_1LF0LE_0RB1LD_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0LD_1RF0RE_0LB1RD_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_03 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RF0RD_1LE---_0LC1LF_1RA0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LF0LD_1RE---_0RC1RF_1LA0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_04 : ~halts (TM_from_str "1RB0RF_1LC---_---0LD_1RE0LE_0RF1LC_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_---0RD_1LE0RE_0LF1RC_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_05 : ~halts (TM_from_str "1RB0RF_1LC---_0LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_06 : ~halts (TM_from_str "1RB0RF_1LC---_0LA1LD_0LE0LD_1RE0RF_1LC1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA1RD_0RE0RD_1LE0LF_1RC1LG_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_07 : ~halts (TM_from_str "1RB0RF_1LC---_0LB0LD_1RE0LE_1RA0LF_1RG1LF_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RB0RD_1LE0RE_1LA0RF_1LG1RF_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_08 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LC_0LE0LG_1RE1LA_0RA1RF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RC_0RE0RG_1LE1RA_0LA1LF_1LC1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_09 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LC_0LE1RB_1RE0RF_0RG1RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RC_0RE1LB_1LE0LF_0LG1LA_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_10 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LC_0LE1RG_1RE0RF_0RG1RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RC_0RE1LG_1LE0LF_0LG1LA_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_11 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LC_1RE0LD_1RA1RF_0LD0RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RC_1LE0RD_1LA1LF_0RD0LG_0RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_12 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_0LC1LE_1RA0RG_1RF1RE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_0RC1RE_1LA0LG_1LF1LE_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_13 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC1RE_1LF1RE_1RG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC1LE_1RF1LE_1LG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_14 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC1RE_1LF1RE_1RG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC1LE_1RF1LE_1LG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_15 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC1RE_1LF1RE_1RG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC1LE_1RF1LE_1LG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_16 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC1RG_1RE0RF_1RA0LB_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC1LG_1LE0LF_1LA0RB_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_17 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC1RG_1RE0RF_1RA0LD_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC1LG_1LE0LF_1LA0RD_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_18 : ~halts (TM_from_str "1RB0RF_1LC---_0LF1LD_1LE1RG_1LC0LE_1RG0LB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RF1RD_1RE1LG_1RC0RE_1LG0RB_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_19 : ~halts (TM_from_str "1RB0RF_1LC---_0LF1RD_1RG0LE_1RA1RC_0LD1LF_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RF1LD_1LG0RE_1LA1LC_0RD1RF_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_20 : ~halts (TM_from_str "1RB0RF_1LC---_0LG0LD_1RE0LC_1RE0LF_1RA1LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RG0RD_1LE0RC_1LE0RF_1LA1RF_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_21 : ~halts (TM_from_str "1RB0RF_1LC---_0LG0RD_1LB1LE_1RA0LB_0RD0RE_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RG0LD_1RB1RE_1LA0RB_0LD0LE_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_22 : ~halts (TM_from_str "1RB0RF_1LC---_0LG1LD_1RE0LF_1RA0RD_1RD1LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RG1RD_1LE0RF_1LA0LD_1LD1RC_0RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_23 : ~halts (TM_from_str "1RB0RF_1LC---_0RG0LD_1LE0LA_0LF0RF_1LC1RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG0RD_1RE0RA_0RF0LF_1RC1LB_1LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_698_24 : ~halts (TM_from_str "1RB0RF_1LC---_1LD0LC_1LE0LC_0RA1LF_0LC0LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD0RC_1RE0RC_0LA1RF_0RC0RG_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
