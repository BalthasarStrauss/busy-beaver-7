(* CTL7D_3488.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3488) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_00 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---0LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_01 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA0LF_1RC1RG_0LE1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA0RD_1RA0RF_1LC1LG_0RE1RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LE0LD_0LB0LA_1RA1LC_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RE0RD_0RB0RA_1LA1RC_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_03 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RE1RD_1LD0LB_1RA1RF_0RG0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LE1LD_1RD0RB_1LA1LF_0LG0LD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_04 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LC_1LE---_1LA1LE_1RA0RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RC_1RE---_1RA1RE_1LA0LG_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_05 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LG_0RE0RA_1RF1LC_0LC1LF_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0RG_0LE0LA_1LF1RC_0RC1RF_1RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_06 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_1LB1LD_0LE1RF_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_1RB1RD_0RE1LF_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_08 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD0RB_1LE1LF_1LG0LD_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1LD0LB_1RE1RF_1RG0RD_1LA0RF_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_09 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LA1RA_1RG0LE_1RF1LE_0RC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RD_1RA1LA_1LG0RE_1LF1RE_0LC0RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_0RE1LG_0LF0LD_1LA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_0LE1RG_0RF0RD_1RA1RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_11 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RC_1LA1LE_---1LF_0LG0LD_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LC_1RA1RE_---1RF_0RG0RD_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_1LE0LF_1LA1LB_1LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD0RC_1RE0RF_1RA1RB_1RG1RA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_13 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LF1LD_0RE0LC_---0LB_1RG0RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RF1RD_0LE0RC_---0RB_1LG0LF_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_14 : ~halts (TM_from_str "1RB1RD_1LC0RC_0RG1RA_1LE1LB_1RE1LF_0LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_0LG1LA_1RE1RB_1LE1RF_0RA0RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_15 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_1RG0RE_---1RF_0LA1RE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_1LG0LE_---1LF_0RA1LE_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_16 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE0RA_1LB0LB_1LB1RF_1RG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_1LE0LA_1RB0RB_1RB1LF_1LG0LE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_17 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LE1RA_1RC0RA_---0LF_0LG1LB_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1RE1LA_1LC0LA_---0RF_0RG1RB_1RD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_18 : ~halts (TM_from_str "1RB1RD_1LC1RC_1RG1LA_1LF0LE_1LD0RF_1RA1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_1LG1RA_1RF0RE_1RD0LF_1LA1RD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD1LC_1RA0LE_1LC0RF_0RD---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD1RC_1LA0RE_1RC0LF_0LD---_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_20 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD0RG_---1LE_0RF1LA_1LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0RD0LG_---1RE_0LF1RA_1RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_21 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1RA_1RE0LD_1RF---_1LG0RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB1LA_1LE0RD_1LF---_1RG0LB_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_22 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RB_0RE0RA_1LF0RG_1LB0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LB_0LE0LA_1RF0LG_1RB0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_23 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD---_1LE1RB_1LF1LE_0RD0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0LD---_1RE1LB_1RF1RE_0LD0RG_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3488_24 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RG0RD_1LE---_1LA0RA_0RC0LB_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_1LG0LD_1RE---_1RA0LA_0LC0RB_1LC1LE") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
