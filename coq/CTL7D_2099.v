(* CTL7D_2099.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2099) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RD0LB_1RE0RC_1RA1LF_0LE1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LD0RB_1LE0LC_1LA1RF_0RE1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_01 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LA0LC_0RE---_1RF1RE_1RA1LF_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RA0RC_0LE---_1LF1LE_1LA1RF_1LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_02 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LC_1LA0LE_0LF0LD_1RF0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RD0RC_1RA0RE_0RF0RD_1LF0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_03 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LC_1LA1RE_1RF1LE_---0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RD0RC_1RA1LE_1LF1RE_---0LA_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_04 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LC_1RE0RF_0RA0RD_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RD0RC_1LE0LF_0LA0LD_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_05 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD1LC_1RE0LD_0LF1LF_---0RA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RD1RC_1LE0RD_0RF1RF_---0LA_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_06 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LE0RB_1RC0RF_1LD1LF_1RA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RE0LB_1LC0LF_1RD1RF_1LA0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_07 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LE0RB_1RC0RF_1RF0LC_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RE0LB_1LC0LF_1LF0RC_1LA0RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_08 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LF1LD_1RE0LC_---0RF_1RG0LA_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1RF1RD_1LE0RC_---0LF_1LG0RA_1RF1LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_09 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_10 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_11 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_12 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_13 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RG0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LG0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_14 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD1RC_1LE0RA_1RG0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_1LD1LC_1RE0LA_1LG0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_15 : ~halts (TM_from_str "1RB1RG_1LC1RE_---1LD_1LE1LF_1RF0RC_1RA0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_---1RD_1RE1RF_1LF0LC_1LA0RD_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_16 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LA0LD_1RE0LC_1LF---_0RG1LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RA0RD_1LE0RC_1RF---_0LG1RF_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_0RE0LA_1RF0RF_1LB1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RC_0LE0RA_1LF0LF_1RB1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_18 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_1LE0RB_1RF0LB_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RC_1RE0LB_1LF0RB_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_19 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LF0LD_1RE0LE_0RB0LG_1LA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RF0RD_1LE0RE_0LB0RG_1RA0LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_20 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RE0LD_0LC1LD_1LF0RG_1LB---_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LE0RD_0RC1RD_1RF0LG_1RB---_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_21 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RF0LD_1LA1LD_0LF0RC_---1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LF0RD_1RA1RD_0RF0LC_---1RG_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_22 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RG1LD_0LE0LC_1RF0LD_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LG1RD_0RE0RC_1LF0RD_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RG1LD_1LE0LC_1RF0RF_1RA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LG1RD_1RE0RC_1LF0LF_1LA0RD_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2099_24 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LA0LD_0LC0LE_1RF1LF_0RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RA0RD_0RC0RE_1LF1RF_0LA0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
