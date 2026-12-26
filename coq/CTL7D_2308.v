(* CTL7D_2308.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2308) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_00 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RE1LD_0RE0LB_1LD1RA_0RG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LE1RD_0LE0RB_1RD1LA_0LG---_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_01 : ~halts (TM_from_str "1RB1RF_0RC0LA_0LD0RB_1RE0LE_1LF1RA_1RA0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_0RD0LB_1LE0RE_1RF1LA_1LA0LG_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_02 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD0RD_1RE1LF_0LD---_0LG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD0LD_1LE1RF_0RD---_0RG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_03 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1RE0LG_1LA1RG_1LB0RE_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1LE0RG_1RA1LG_1RB0LE_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_04 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LE0LD_1LE---_0RA0LB_0RG0RD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RE0RD_1RE---_0LA0RB_0LG0LD_0LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_05 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RG1LE_1RD1RA_0LF0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LG1RE_1LD1LA_0RF0LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1LC1LE_1LB0LE_0RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1RC1RE_1RB0RE_0LC1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF0LD_1LA1LC_1RF---_0LF1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF0RD_1RA1RC_1LF---_0RF1LG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD1LB_0RE0RC_1LF1RE_0RA0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD1RB_0LE0LC_1RF1LE_0LA0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD0LB_1LA0RF_1LG1RD_0LD1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1RD0RB_1RA0LF_1RG1LD_0RD1LE_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_10 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_11 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LF1LD_1RE0LC_---1RA_1RG1RE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RF1RD_1LE0RC_---1LA_1LG1LE_0RE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_12 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1LC_1RA1RE_0RE1LB_---0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1RC_1LA1LE_0LE1RB_---0LG_1LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_13 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LE_0LF0RC_1LB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RB0RE_0RF0LC_1RB1LG_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_14 : ~halts (TM_from_str "1RB1RF_1RC0RF_0LD1LF_0RE1LD_---1LF_1RA0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_0RD1RF_0LE1RD_---1RF_1LA0RG_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_15 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD---_1LE0RF_0LF0LD_1LG0RD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD---_1RE0LF_0RF0RD_1RG0LD_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_16 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_0RF0RC_1LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_0LF0LC_1RG---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_17 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RF1LD_0LE1LC_1LC0RD_---1RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1LF1RD_0RE1RC_1RC0LD_---1LA_1RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_18 : ~halts (TM_from_str "1RB1RG_0RC0RF_0RD1RC_0LE0LB_1LE1LA_---1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0LD1LC_0RE0RB_1RE1RA_---1LG_1LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_19 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LC1LD_0LE0LD_1RA0RC_1RE0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RC1RD_0RE0RD_1LA0LC_1LE0LE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_20 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RD_1LE0LD_1LA0LC_1RB1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LD_1RE0RD_1RA0RC_1LB1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_21 : ~halts (TM_from_str "1RB1RG_1LC---_0LA0LD_1RE0RG_0RF0RG_0RB1RE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RA0RD_1LE0LG_0LF0LG_0LB1LE_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_22 : ~halts (TM_from_str "1RB1RG_1LC---_0RF0LD_0LE1LD_1RC1LE_1RA0LE_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LF0RD_0RE1RD_1LC1RE_1LA0RE_0LF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_23 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC0LF_1RA0RC_1LD0RF_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_1RC0RF_1LA0LC_1RD0LF_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2308_24 : ~halts (TM_from_str "1RB1RG_1LC---_1RE1LD_1LC0LC_0LC0LF_0RA1RF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE1RD_1RC0RC_0RC0RF_0LA1LF_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
