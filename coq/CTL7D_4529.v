(* CTL7D_4529.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4529) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_00 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF1LD_1RB---_1LE0RB_1LA0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF1RD_1LB---_1RE0LB_1RA0RG_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_01 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0LD_0LE---_1RC0LC_1RD1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0RF0RD_0RE---_1LC0RC_1LD1RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_02 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RG_1RG0LE_1LA0LF_1LC---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LG_1LG0RE_1RA0RF_1RC---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_03 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD---_1RE1LA_1LD1RG_0LA1LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD---_1LE1RA_1RD1LG_0RA1RA_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_04 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RG1LD_0LE0RE_1RE1LB_1LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LG1RD_0RE0LE_1LE1RB_1RA0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_05 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RA1LC_0RE1RA_1RF1RF_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LA1RC_0LE1LA_1LF1LF_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0LF_0LE0RA_0RF1LD_1RB1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD0RF_0RE0LA_0LF1RD_1LB1RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0LE_0LD1LE_0LC1RG_---1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0RE_0RD1RE_0RC1LG_---1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_08 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RA_0LB1RB_0LA0RF_---0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1RD1LA_0RB1LB_0RA0LF_---0LG_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1LC0RE_0RC0RA_1LG1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1RC0LE_0LC0LA_1RG1LB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_10 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_1LE---_0RC1LA_1LB0LB_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1LG_1RE---_0LC1RA_1RB0RB_1LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4529_11 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RC1RD_1RE---_0RF0RG_1LG0LC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_0LC1LD_1LE---_0LF0LG_1RG0RC_1RB0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_12 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_1RA0LE_0RF0LF_1RD1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RA0RD_1LA0RE_0LF0RF_1LD1RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0RF---_1RA1LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0LF---_1LA1RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_14 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0LF---_1RC1LB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0RF---_1LC1RB_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_15 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_1LB1LG_1RA0LF_0LC---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RG_1LA0RF_0RC---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_16 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA---_---0LB_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA---_---0RB_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_17 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RE_1LG0LF_1RA1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE1LE_1RG0RF_1LA1RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_18 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LD0LB_1RA0RE_1LF1RD_1LG---_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RD0RB_1LA0LE_1RF1LD_1RG---_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_19 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1LF1RE_---0RC_1RA1LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0RC_1RF1LE_---0LC_1LA1RG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_20 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1LA_0LD1LE_0LF0LE_1RB---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1RA_0RD1RE_0RF0RE_1LB---_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_21 : ~halts (TM_from_str "1RB0RD_0RC0RB_1RD0RD_1LA0LE_1LE0LF_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_1LD0LD_1RA0RE_1RE0RF_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_22 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA0LD_1RE1LE_1RC0LE_0RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA0RD_1LE1RE_1LC0RE_0LF0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_23 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1LG_1LE0LA_0LF---_0RB0LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1RG_1RE0RA_0RF---_0LB0RB_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4529_24 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LD1RC_1RA0LB_0RD1LG_1RE0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RF_1RD1LC_1LA0RB_0LD1RG_1LE0LF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
