(* CTL7D_2558.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2558) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_00 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RE1LD_1RE1LF_1RA0RC_1LG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0LE1RD_1LE1RF_1LA0LC_1RG0LB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LF0LD_1LE1LA_0RF0LB_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0RF0RD_1RE1RA_0LF0RB_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_02 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG0LD_1LE0RE_1LF0LB_0LC---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG0RD_1RE0LE_1RF0RB_0RC---_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_03 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LD_1LE0RF_1LF0LG_1LA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RD_1RE0LF_1RF0RG_1RA1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LD_1LA1LD_0RG1RF_1LC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1RD_1RA1RD_0LG1LF_1RC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD1LD_1LE---_1LA1RA_0RA0RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD1RD_1RE---_1RA1LA_0LA0LG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_1LE1LE_1LA0LG_0RB1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RD1RC_1RE1RE_1RA0RG_0LB1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_07 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RG0LD_0LE1LA_0RF---_1RA1LF_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LG0RD_0RE1RA_0LF---_1LA1RF_1LF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_08 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LF0LD_0RE1LG_0RB1RE_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_0RF0RD_0LE1RG_0LB1LE_0RA1RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_09 : ~halts (TM_from_str "1RB0LC_1LC1LD_1LA1LB_1RG1LE_1RE0RF_1LC0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1RA1RB_1LG1RE_1LE0LF_1RC0LD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LA1LD_1LE1RA_1RF0RB_1RD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RA1RD_1RE1LA_1LF0LB_1LD1LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RE1LD_1LE1LA_1RF1LA_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LE1RD_1RE1RA_1LF1RA_1LG0LA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_0RB0LF_1RD0RF_1LA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_0LB0RF_1LD0LF_1RA0LG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA0LD_1LE0LD_0RF0RC_1LB0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA0RD_1RE0RD_0LF0LC_1RB0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_0RE1LC_0RA---_1RG1RE_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_0LE1RC_0LA---_1LG1LE_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_1LE1RB_0RD0LF_0RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_1RE1LB_0LD0RF_0LG1RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_16 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LC_1RE0LD_1RE0RF_0LG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RC_1LE0RD_1LE0LF_0RG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_17 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LE_1LC---_1RB1LA_1RG0RE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RE_1RC---_1LB1RA_1LG0LE_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_18 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LG_0RF1LC_1LD1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RG_0LF1RC_1RD1LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_19 : ~halts (TM_from_str "1RB0LD_0LC1RE_0LB1LD_1RE0LA_1RG1RF_1LF0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0RB1RD_1LE0RA_1LG1LF_1RF0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_20 : ~halts (TM_from_str "1RB0LD_0LC1RE_0RA1LD_1LA0LF_0RB1RC_1LA0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0LA1RD_1RA0RF_0LB1LC_1RA0RG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_21 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LD1LC_1LE1LD_0LF0LE_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0RD1RC_1RE1RD_0RF0RE_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_22 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RE_1LA0LA_1RF---_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD1LE_1RA0RA_1LF---_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_23 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_0RF1RG_0LA1LA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_0LF1LG_0RA1RA_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2558_24 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LE_1RG0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RE_1LG0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
