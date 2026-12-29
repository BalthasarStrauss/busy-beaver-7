(* CTL7D_6426.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6426) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_1LC---_1RG0LF_0RB1LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0LD_1RC---_1LG0RF_0LB1RF_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1RF_0LA0LE_1LG0RC_0RB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1LF_0RA0RE_1RG0LC_0LB1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_02 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LB1LD_1RE0RB_0RF0RE_1RA---_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_1RB1RD_1LE0LB_0LF0LE_1LA---_0RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RA_1LE0LE_0RB1LA_1RD1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF0LA_1RE0RE_0LB1RA_1LD1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LC1LD_0LE0RB_0RB1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RC1RD_0RE0LB_0LB1RF_0RA0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_05 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LC1RD_0RB1LA_1LF---_0RD1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RC1LD_0LB1RA_1RF---_0LD1RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LA_1LA1RA_1LF0LA_0RG0LA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0RA_1RA1LA_1RF0RA_0LG0RA_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_07 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA1LF_0RB0LG_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_0RA1RF_0LB0RG_0LA0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6426_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1LF_1LA0RB_0LE1RC_1LG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1RF_1RA0LB_0RE1LC_1RG---_0LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_10 : ~halts (TM_from_str "1RB0LE_1LC---_1RF0LD_0LE1RG_1RC1LE_0RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LF0RD_0RE1LG_1LC1RE_0LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_11 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RB_0LD1LA_1LF0RB_1RA0LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LB_0RD1RA_1RF0LB_1LA0RG_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_12 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD---_0LD1RA_0RF0RE_0RC0LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD---_0RD1LA_0LF0LE_0LC0RG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_13 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RD0LC_0RE1RD_1LB1RE_1LG---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LD0RC_0LE1LD_1RB1LE_1RG---_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LG1LD_0LE0LF_1RE1RA_---0RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RG1RD_0RE0RF_1LE1LA_---0LA_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_15 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LD0LA_0LF0RF_0RB1RD_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LE_1RD0RA_0RF0LF_0LB1LD_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6426_16 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0LE0RG_1RG0LF_0LD1RG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0RE0LG_1LG0RF_0RD1LG_1RF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_17 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_18 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RD1RB_1LE0RC_0LE1LF_1LA1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LD1LB_1RE0LC_0RE1RF_1RA1LC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_19 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_1LF1LE_0RB0LA_0LD0RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LC_1RF1RE_0LB0RA_0RD0LE_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LE_---0LE_1LA1RF_1RC0RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RE_---0RE_1RA1LF_1LC0LF_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_21 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1LE0LD_1LB0LF_1LA---_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1RE0RD_1RB0RF_1RA---_1LG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_22 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RG_1LF---_0LC0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0LG_1RF---_0RC0RE_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_23 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1RE1RC_0LE1LF_1LG---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1LE1LC_0RE1RF_1RG---_0RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6426_24 : ~halts (TM_from_str "1RB0RA_1RC0RB_1LD1LC_0LG0LE_0LE1LF_1RA1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_1RD1RC_0RG0RE_0RE1RF_1LA1LA_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
