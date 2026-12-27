(* CTL7D_4694.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4694) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_00 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RG_1LE0LE_1RB0LD_1LF0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LG_1RE0RE_1LB0RD_1RF0LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_01 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LF1LD_0RE0LC_1RA0LD_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RF1RD_0LE0RC_1LA0RD_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_02 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RF_1LE1RB_1LD1LB_---1RA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LF_1RE1LB_1RD1RB_---1LA_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_03 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_1RD0LE_1RA1LE_0RG0RF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LF0RD_1LD0RE_1LA1RE_0LG0LF_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_0LE0LF_1LB---_1LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_0RE0RF_1RB---_1RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_05 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1LG0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1RG0LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_06 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_0RE0LD_1RA1RF_1LA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_0LE0RD_1LA1LF_1RA1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_07 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RG0LD_0LE0LC_1LF---_0LB0LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LG0RD_0RE0RC_1RF---_0RB0RF_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_08 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_09 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LB1LD_1RE1RF_---1RA_1LG0RF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1RB1RD_1LE1LF_---1LA_1RG0LF_1RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_10 : ~halts (TM_from_str "1RB1RD_1LC---_1LE0RA_1LE1RC_1LF1RE_0RD1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE0LA_1RE1LC_1RF1LE_0LD1RG_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_11 : ~halts (TM_from_str "1RB1RD_1LC1LD_0LB1LA_1RF1RE_1LB0RE_---1LG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0RB1RA_1LF1LE_1RB0LE_---1RG_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_12 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA---_1LE1RA_1LF0LF_1RG0LE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_0RA---_1RE1LA_1RF0RF_1LG0RE_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_13 : ~halts (TM_from_str "1RB1RD_1RC1LE_0LA---_1RE0LG_1RF0RD_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_0RA---_1LE0RG_1LF0LD_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_14 : ~halts (TM_from_str "1RB1RE_0LC---_1LD0LD_1RE0LC_1LF0RD_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD0RD_1LE0RC_1RF0LD_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_15 : ~halts (TM_from_str "1RB1RE_1LC1LD_1LB1RD_1RG0LA_0RF0LC_0RC0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1RB1LD_1LG0RA_0LF0RC_0LC0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RD0LC_1RA1LG_1LE1LF_0LD0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LD0RC_1LA1RG_1RE1RF_0RD0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_17 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RE_0LE0LD_1LB1RA_0LG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LE_0RE0RD_1RB1LA_0RG0RB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_18 : ~halts (TM_from_str "1RB1RF_0LC---_0RF0LD_0LE1LD_1RC1LE_1RG0LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LF0RD_0RE1RD_1LC1RE_1LG0RE_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_19 : ~halts (TM_from_str "1RB1RF_0LC---_0RF0LD_0LE1LD_1RC1LE_1RG0LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LF0RD_0RE1RD_1LC1RE_1LG0RE_1LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_20 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_21 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_22 : ~halts (TM_from_str "1RB1RF_1LC0LG_1LD1LC_1RE0LD_1RA1LF_1LA0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_1RD1RC_1LE0RD_1LA1RF_1RA0LD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_23 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RE0LD_1LC1LG_1LF1RE_1LB0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_0LE0RD_1RC1RG_1RF1LE_1RB0LA_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4694_24 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
