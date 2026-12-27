(* CTL7D_4896.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4896) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1RC_1LF1LE_1LD0LD_1RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1LC_1RF1RE_1RD0RD_1LG1LC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4896_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_1LB1LG_1LA1LE_0RA1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_1RB1RG_1RA1RE_0LA1LA_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LB_1LE1RB_1RF0LC_---1RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RB_1RE1LB_1LF0RC_---1LE_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4896_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF1LD_1LE0RF_1LC---_1LA1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF1RD_1RE0LF_1RC---_1RA1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1RE1LG_0RF---_1RA1RE_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1LE1RG_0LF---_1LA1LE_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0RG1RE_1RC0RF_---1LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0LG1LE_1LC0LF_---1RG_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_06 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1LG_1LC1LA_1LF1RE_1LD0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD1RG_1RC1RA_1RF1LE_1RD0LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_07 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD---_1RG0LE_1LA1LE_0RA1RD_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD---_1LG0RE_1RA1RE_0LA1LD_1RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_08 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0RE_0RD1LA_---1RF_1LG1RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0LE_0LD1RA_---1LF_1RG1LB_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_09 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LA0RF_0LE1LD_1RB1LG_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RA0LF_0RE1RD_1LB1RG_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_10 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RA_0LE---_0LF1RE_0LA1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD0LA_0RE---_0RF1LE_0RA1LG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_11 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1LA_0LA0RE_0LG0RF_0RC---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD1RA_0RA0LE_0RG0LF_0LC---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_1RD---_1LE1RB_0LF0LE_1LA1LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1LD---_1RE1LB_0RF0RE_1RA1RF_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4896_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RD_1LB1RE_0RD0RF_0RA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LD_1RB1LE_0LD0LF_0LA0LG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_14 : ~halts (TM_from_str "1RB0LC_0LC0RD_1RF1LA_1RE0RF_0LF---_1LC1RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1LF1RA_1LE0LF_0RF---_1RC1LG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_15 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1LD_0RG1RF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1RD_0LG1LF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_16 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RG_1RF0RD_0RA---_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LG_1LF0LD_0LA---_1LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_17 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LF0LD_0RE0LB_0RC1RA_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LE_1RF0RD_0LE0RB_0LC1LA_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4896_18 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE0LB_1LA0LE_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE0RB_1RA0RE_1LB0LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4896_19 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD0RC_1LE1RB_1LA0LE_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1LD0LC_1RE1LB_1RA0RE_1LB0LG_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_20 : ~halts (TM_from_str "1RB0LC_0RC0LA_1RD0RG_0RE---_1RF1LF_0LG0RC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RA_1LD0LG_0LE---_1LF1RF_0RG0LC_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_21 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LG_1LE0RF_1LA1LD_0LG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RG_1RE0LF_1RA1RD_0RG1LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_22 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LC_1LE0RG_1LA0LF_0RB---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RC_1RE0LG_1RA0RF_0LB---_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_23 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LC_1LE0RG_1LA0LF_0RC---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RC_1RE0LG_1RA0RF_0LC---_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4896_24 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LC_1LE0RG_1LA1LF_1LE---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RC_1RE0LG_1RA1RF_1RE---_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
