(* CTL7D_4638.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4638) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_00 : ~halts (TM_from_str "1RB1RE_1RC1LF_0LD---_1LE0LE_1RF0LD_1RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_0RD---_1RE0RE_1LF0RD_1LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_01 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RE_0LE0LD_1LB1RA_1LG0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LE_0RE0RD_1RB1LA_1RG0RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_02 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RA1LD_1RE1LC_1RG0RC_0RB0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LA1RD_1LE1RC_1LG0LC_0LB0RB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_03 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_0LE1LF_0RA---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_0RE1RF_0LA---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_04 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_1RF---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_1LF---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_05 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD1LG_1LE---_1RF1LE_1RA0LC_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1LD1RG_1RE---_1LF1RE_1LA0RC_0RE1RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_06 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_0RE0LE_1RA0LG_1RA0RE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_0LE0RE_1LA0RG_1LA0LE_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_07 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1LD_1LC0LC_0RA0LE_0RC1RG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE1RD_1RC0RC_0LA0RE_0LC1LG_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE1LB_0RF0LF_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE1RB_0LF0RF_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RD0LC_1LE0RD_1RA0LE_1RD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LD0RC_1RE0LD_1LA0RE_1LD1LG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RA0RC_1LB0LC_1RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LA0LC_1RB0RC_1LC1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_12 : ~halts (TM_from_str "1RB1RF_1RC1LF_1LD0LC_1RD1LE_0LC1LA_0RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RF_1RD0RC_1LD1RE_0RC1RA_0LG0LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_13 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_14 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD0RE_1LE0RA_0LF0LD_1LC0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD0LE_1RE0LA_0RF0RD_1RC0RF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_15 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_1RF0RC_1LD---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_1LF0LC_1RD---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_16 : ~halts (TM_from_str "1RB1RG_1LC---_0RD0RC_1LE1RD_1RE0LF_1RA1LF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LD0LC_1RE1LD_1LE0RF_1LA1RF_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_17 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RG1LE_0LD1LF_1LC0RD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LG1RE_0RD1RF_1RC0LD_0LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_18 : ~halts (TM_from_str "1RB1RG_1LC---_1RG1LD_0LE0LC_0RF0LE_1RA1LC_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LG1RD_0RE0RC_0LF0RE_1LA1RC_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LC_1RD0RE_1LF1RA_0LE---_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RC_1LD0LE_1RF1LA_0RE---_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_20 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LD0RC_1LE0LE_1RF0LD_1RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1RD0LC_1RE0RE_1LF0RD_1LA0LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_1LD0RA_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_1RD0LA_0LC0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_23 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4638_24 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RC_0RC1LE_1LF0LD_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LC_0LC1RE_1RF0RD_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
