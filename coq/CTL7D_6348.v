(* CTL7D_6348.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6348) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RD_1LB1LE_0LF---_1LA0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LD_1RB1RE_0RF---_1RA0LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_01 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1LE_0LA0LF_1RF1LA_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1RE_0RA0RF_1LF1RA_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_02 : ~halts (TM_from_str "1RB0LE_0RC1LD_0LD1LF_1LA0RG_1LB1LC_1RG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_0RD1RF_1RA0LG_1RB1RC_1LG---_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_03 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1RB_0LD1LE_0LB0LG_0LA1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD1LB_0RD1RE_0RB0RG_0RA1LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RF_1LA0RC_1LB1LF_1RD1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LF_1RA0LC_1RB1RF_1LD1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_05 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD1LC_1LE1RB_1RA1LD_---1RG_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_06 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RE1LD_1LA0RE_1RD0RF_1LC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1LE1RD_1RA0LE_1LD0LF_1RC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_07 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_0LE---_1RG1LA_1RC0LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_0RE---_1LG1RA_1LC0RG_1RB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD---_0LE0LF_0RB1LF_1LE0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD---_0RE0RF_0LB1RF_1RE0LG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LA_1RB1RB_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RA_1LB1LB_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG0LD_1RA0RE_0LE0RA_---1LG_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LG0RD_1LA0LE_0RE0LA_---1RG_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_11 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RA0LD_1LE0RB_1LA0RD_1LG---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LA0RD_1RE0LB_1RA0LD_1RG---_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LB0RD_---0RE_1LF1RE_1LG1LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RB0LD_---0LE_1RF1LE_1RG1RA_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LB0LD_1RA0RF_0RD0RE_0LF0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RB0RD_1LA0LF_0LD0LE_0RF0LA_---1RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LD_1RE1LB_1RG1RA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RD_1LE1RB_1LG1LA_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA1RD_1RF0LE_0LC0RD_1LD0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RA1LD_1LF0RE_0RC0LD_1RD0LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_16 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD---_1RE0RF_0LE1LB_1LA0RC_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD---_1LE0LF_0RE1RB_1RA0LC_0RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_17 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LA_0RE0RB_0RF1LC_1LB---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RA_0LE0LB_0LF1RC_1RB---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD0LF_1RE0RF_1LC0RF_1LA1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD0RF_1LE0LF_1RC0LF_1RA1RC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_19 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD---_1LE0LE_0LF1LF_1RG0RD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD---_1RE0RE_0RF1RF_1LG0LD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_20 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA0LD_1LE0LE_1LF1RG_0LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_1RA0RD_1RE0RE_1RF1LG_0RC0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE0RA_1RF0LG_1RD1RE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE0LA_1LF0RG_1LD1LE_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_22 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0LE_1LF---_0LC0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0RE_1RF---_0RC0RE_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0LE1RG_0RB---_0LG0LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_0RE1LG_0LB---_0RG0RC_1RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6348_24 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1RA_1LB0RC_---0LF_1LD1LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD1LA_1RB0LC_---0RF_1RD1RG_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
