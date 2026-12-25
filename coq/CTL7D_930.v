(* CTL7D_930.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 930) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_00 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RB_1LE0LC_0RA0LD_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LB_1RE0RC_0LA0RD_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_01 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RD_0RB0LE_1RA1LF_1LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LD_0LB0RE_1LA1RF_1RG0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_02 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RG_1RB1LE_0RB1LC_1RA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LG_1LB1RE_0LB1RC_1LA0RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_03 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD0LC_1LE1RA_0RA1LC_---1RG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD0RC_1RE1LA_0LA1RC_---1LG_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_04 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD1RE_0LE1LD_0RG1LF_1RA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD1LE_0RE1RD_0LG1RF_1LA0RF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_05 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD1RE_0LE1LD_0RG1LF_1RA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD1LE_0RE1RD_0LG1RF_1LA0RF_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_06 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD1RE_0LE1LD_1RG1LF_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD1LE_0RE1RD_1LG1RF_1LA0RF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_07 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD1RE_0LE1LD_1RG1LF_1RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD1LE_0RE1RD_1LG1RF_1LA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_08 : ~halts (TM_from_str "1RB1LB_1RC0RG_0LD0RF_0LE1LE_1RB1LD_---1RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_0RD0LF_0RE1RE_1LB1RD_---1LC_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_09 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD1RC_1LE1RD_0LB1LF_1LD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD1LC_1RE1LD_0RB1RF_1RD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_10 : ~halts (TM_from_str "1RB1LB_1RC1LA_1LD1RE_0RB0LC_0RF0LG_---0RD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_1RD1LE_0LB0RC_0LF0RG_---0LD_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_11 : ~halts (TM_from_str "1RB1LB_1RC1LA_1RD0LG_1RE0RA_1RF---_0LA0RD_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_1LD0RG_1LE0LA_1LF---_0RA0LD_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_12 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0LE_1RF0LA_---0LC_0RG0LF_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RB_1RD0RE_1LF0RA_---0RC_0LG0RF_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_13 : ~halts (TM_from_str "1RB1LB_1RC1LC_0RD0LE_1LA1RB_0LB1LF_0RG0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_0LD0RE_1RA1LB_0RB1RF_0LG0RD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_14 : ~halts (TM_from_str "1RB1LB_1RC1LC_1RD0LB_1RE1RF_0LC---_1RG0RB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1LD0RB_1LE1LF_0RC---_1LG0LB_0LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_15 : ~halts (TM_from_str "1RB1LB_1RC1LD_0RD0RF_1LE0RC_1LA1LG_0LA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_0LD0LF_1RE0LC_1RA1RG_0RA0RF_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_16 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA0RF_1LE0LG_1LB0LA_1RA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA0LF_1RE0RG_1RB0RA_1LA0LE_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_17 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA1RF_1LE0LB_0RD1RB_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA1LF_1RE0RB_0LD1LB_0LG1LE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_18 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LB1RE_0LE0LB_0RF0LC_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RB1LE_0RE0RB_0LF0RC_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_19 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LD0LC_1LA1RE_0RF0LE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1RD0RC_1RA1LE_0LF0RE_0LG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_20 : ~halts (TM_from_str "1RB1LB_1RC1LD_1RD0RA_1RE0LF_1LF1RD_0LA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1LD0LA_1LE0RF_1RF1LD_0RA0RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_21 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RE_0LA1LD_1RF0RD_1RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0LE_0RA1RD_1LF0LD_1LG0RF_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_22 : ~halts (TM_from_str "1RB1LB_1RC1LG_0RD1RE_0RE0RA_1LF1RB_1RC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RG_0LD1LE_0LE0LA_1RF1LB_1LC1RA_---0RF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_23 : ~halts (TM_from_str "1RB1LB_1RC1LG_0RD1RE_0RE1RC_1LF1RB_1RC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RG_0LD1LE_0LE1LC_1RF1LB_1LC1RA_---0RF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_930_24 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0RA_1LE1LD_1RC1LF_---0LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0LA_1RE1RD_1LC1RF_---0RG_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
