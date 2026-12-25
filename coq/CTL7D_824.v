(* CTL7D_824.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 824) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RF_1LE0LE_0LA0LD_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LF_1RE0RE_0RA0RD_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_01 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RG_1LE0LF_0RA0LD_0LA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0LG_1RE0RF_0LA0RD_0RA0RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_02 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD0LA_1LE0LF_1RB1LD_---0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD0RA_1RE0RF_1LB1RD_---0RG_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_03 : ~halts (TM_from_str "1RB1LA_0RC0RA_1RD1LG_1LE1LB_---0LF_1LC0LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1LD1RG_1RE1RB_---0RF_1RC0RD_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_04 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LC0LD_0RE1LF_1RA1RC_0LG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LC_1RC0RD_0LE1RF_1LA1LC_0RG1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_05 : ~halts (TM_from_str "1RB1LA_0RC0RD_0LD1RG_0RE0LF_1LC---_1RA0LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_0RD1LG_0LE0RF_1RC---_1LA0RA_1LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_06 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LA0LB_1LE1RD_1LC0LF_1LG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RA0RB_1RE1LD_1RC0RF_1RG1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_07 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0LF_1LE1RA_1RD1LC_1LG0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RD0RF_1RE1LA_1LD1RC_1RG0RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_08 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD1RE_0LA0LB_0RD1RF_1RG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RD1LE_0RA0RB_0LD1LF_1LG0RA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_09 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD1RG_1LD0LE_1RA0LF_0LE1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD1LG_1RD0RE_1LA0RF_0RE1RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_10 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LA1RA_1RD1LF_0LG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RA1LA_1LD1RF_0RG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_11 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LA1RA_1RD1LF_0LG0RE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RA1LA_1LD1RF_0RG0LE_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_12 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LA1RA_1RD1LF_0LG0RG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RA1LA_1LD1RF_0RG0LG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_13 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LA1RA_1RD1LF_1RE0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RA1LA_1LD1RF_1LE0RG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_14 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LA1RA_1RD1LF_1RG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RA1LA_1LD1RF_1LG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_15 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD---_1LE1RE_1LD0LF_1RA0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD---_1RE1LE_1RD0RF_1LA0RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_16 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD1RE_1LA1LF_1RF0LA_1LE0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD1LE_1RA1RF_1LF0RA_1RE0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_17 : ~halts (TM_from_str "1RB1LA_0RC0RE_0RD1RG_0LE0LG_1LD0LF_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_0LD1LG_0RE0RG_1RD0RF_1LA0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_18 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LC0LD_1RA0RF_0LE1RD_0LF0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RC0RD_1LA0LF_0RE1LD_0RF0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_19 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1LA_0LA0LG_1LF1RE_0LB0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD1RA_0RA0RG_1RF1LE_0RB0RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_20 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD0RF_0LA0RF_1LF---_0LG0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1LD0LF_0RA0LF_1RF---_0RG0RF_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_21 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD0RG_1LE0LG_0LF0LF_1RC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1LD0LG_1RE0RG_0RF0RF_1LC---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_22 : ~halts (TM_from_str "1RB1LA_0RC0RE_1RD1RG_0LE---_0LE1LF_1RC0LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1LD1LG_0RE---_0RE1RF_1LC0RA_1RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_23 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LD---_1RE1LF_0LA0RG_1RA1LD_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0RD---_1LE1RF_0RA0LG_1LA1RD_0LD0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_824_24 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RA_0RE0LE_1LF1RG_1LE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LA_0LE0RE_1RF1LG_1RE0RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
