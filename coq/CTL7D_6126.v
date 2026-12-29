(* CTL7D_6126.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6126) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_00 : ~halts (TM_from_str "1RB1LB_1RC0RB_0RD1RF_1LE1LF_0LF---_1LG0LG_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0LD1LF_1RE1RF_0RF---_1RG0RG_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_01 : ~halts (TM_from_str "1RB1LB_1RC0RG_0LD1LA_0RE0RD_1LF---_0LF1RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_0RD1RA_0LE0LD_1RF---_0RF1LA_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_02 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LG_1LF0RE_0RF1RE_1LD0LG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD1RG_1RF0LE_0LF1LE_1RD0RG_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_03 : ~halts (TM_from_str "1RB1LC_0LC1LG_1LE0RD_1RC0RF_0RD0LF_1LA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RG_1RE0LD_1LC0LF_0LD0RF_1RA1RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1RD_1LE0RC_1LF1LE_0RD0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1LD_1RE0LC_1RF1RE_0LD0RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD---_0LE0LD_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD---_0RE0RD_0LE1LF_1RG1LB_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD0LC_1LG1LE_0LB1LE_1RB1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD0RC_1RG1RE_0RB1RE_1LB1LF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_07 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_0RF0LE_1LA1LF_0LC1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_0LF0RE_1RA1RF_0RC1RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_08 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RB_1RG0LE_1LA1LF_0LC---_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LB_1LG0RE_1RA1RF_0RC---_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_09 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RG_1RA0LE_1LA1LF_0LC---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LG_1LA0RE_1RA1RF_0RC---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_10 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD0RF_0RE1LF_1LA1RE_0LB0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RG_1RD0LF_0LE1RF_1RA1LE_0RB0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_11 : ~halts (TM_from_str "1RB1LD_1LC1LA_0LF1RA_1LG1RE_0RB0RE_0LC1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0RF1LA_1RG1LE_0LB0LE_0RC1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LB1LD_1RD1RE_---1RB_1LG0RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RB1RD_1LD1LE_---1LB_1RG0LA_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_13 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LD0RB_0RF0LE_1LG0RC_0LD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RD0LB_0LF0RE_1RG0LC_0RD0RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_14 : ~halts (TM_from_str "1RB1LE_0LC0RC_1LA1LD_0LE---_1LF0RG_0RG0LC_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LC_1RA1RD_0RE---_1RF0LG_0LG0RC_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_15 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RG_0LA0RC_1LF0LE_1LD---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0RD0LG_0RA0LC_1RF0RE_1RD---_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_16 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD0RG_1LD1RA_1RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_0RD0LG_1RD1LA_1LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_17 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_0LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RC_0RC0RF_0RG0RA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_18 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0RF_1LD0RA_0LE1RA_0RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0LF_1RD0LA_0RE1LA_0LG---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_19 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD---_1LD0RA_0LE1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD---_1RD0LA_0RE1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_20 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RF_1LE0LD_0RE0RB_0LA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LF_1RE0RD_0LE0LB_0RA0LG_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_21 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1LB_---0LA_0RF0LG_1RG1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1RB_---0RA_0LF0RG_1LG1LE_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_22 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0RC_1LE1RF_0LA---_1LG0RB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0LC_1RE1LF_0RA---_1RG0LB_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_23 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD1LF_1LE---_0LE1RA_1RG0RB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0LD1RF_1RE---_0RE1LA_1LG0LB_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6126_24 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1LF_1LE---_0LE1RA_1LB0LE_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD1RF_1RE---_0RE1LA_1RB0RE_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
