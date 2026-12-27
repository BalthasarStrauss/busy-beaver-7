(* CTL7D_6096.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6096) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_00 : ~halts (TM_from_str "1RB1LC_1RC0LG_0RD---_0RE1RD_1LF1LG_0LB0LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_0LD---_0LE1LD_1RF1RG_0RB0RF_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RB0LE_1LF1LG_0RE---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_0LB0RE_1RF1RG_0LE---_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_02 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA1RC_1LE1LG_1RF0RE_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA1LC_1RE1RG_1LF0LE_---0RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_03 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RC_1LE0LA_1LG1LF_0LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD1LC_1RE0RA_1RG1RF_0RC0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_04 : ~halts (TM_from_str "1RB1LD_0RC1RA_0RD0RB_0RE0LG_1LF1RC_1LE---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0LD0LB_0LE0RG_1RF1LC_1RE---_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_05 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RE_0RB0LA_1LF1RB_---1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA1LE_0LB0RA_1RF1LB_---1RG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_06 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LB_---1RE_0RG1RC_0LE1LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RB_---1LE_0LG1LC_0RE1RF_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_07 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LB_0RG1RE_0RD1RC_0LE1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RB_0LG1LE_0LD1LC_0RE1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_08 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RE0LC_1LF0RG_0LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LE0RC_1RF0LG_0RA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_09 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_0LE0LC_1LF0RG_---0LG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_0RE0RC_1RF0LG_---0RG_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LB_1LE0RB_0RF0LD_1RG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RB_1RE0LB_0LF0RD_1LG1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_1LB0LC_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RG0LA_1RE---_1RF0LB_1RB0RC_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_12 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_1LB0RG_0RF1LF_1RA---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RE0LA_1RB0LG_0LF1RF_1LA---_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RD0LB_1LF0RE_0RA1RE_1RE1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LD0RB_1RF0LE_0LA1LE_1LE1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD1RB_0LB0LA_0RB1LF_---1LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RD1LB_0RB0RA_0LB1RF_---1RG_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_15 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RE_1RE0LB_1RA1RC_---0LG_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LE_1LE0RB_1LA1LC_---0RG_0LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_16 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD0RG_1LE1LG_1RF1RE_1LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD0LG_1RE1RG_1LF1LE_1RA0RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LD_0LE0RE_0LF1LA_0LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1RD_0RE0LE_0RF1RA_0RC1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_18 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA---_0RE0LD_1LC0RE_0LA1RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA---_0LE0RD_1RC0LE_0RA1LG_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_19 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_0LF1LE_0RG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_0RF1RE_0LG0LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_20 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RB_1LF1RC_0LD0LC_1LC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LB_1RF1LC_0RD0RC_1RC0RG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RB_1LE1RG_0LF0LE_0LA0RB_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LB_1RE1LG_0RF0RE_0RA0LB_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_22 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD0RA_1LE1RG_0LE0LF_1LB1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD0LA_1RE1LG_0RE0RF_1RB1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_23 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RF_0LD1RA_0RB0RE_0RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LF_0RD1LA_0LB0LE_0LG---_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6096_24 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD0RB_1LA1RC_0LF---_1LF1LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD0LB_1RA1LC_0RF---_1RF1RG_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
