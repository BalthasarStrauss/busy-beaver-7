(* CTL7D_6415.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6415) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6415_00 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1LF_0RB0LE_0LF0LD_0RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD1RF_0LB0RE_0RF0RD_0LA1RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_01 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD0LE_1LE---_1LE0LF_0LF1RA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD0RE_1RE---_1RE0RF_0RF1LA_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_02 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RC_1LE1LF_1LG1LA_---1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD0LC_1RE1RF_1RG1RA_---1RE_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_03 : ~halts (TM_from_str "1RB1RC_0RC0LF_0RD0LE_1LE1RD_0LA1LB_1LG1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RF_0LD0RE_1RE1LD_0RA1RB_1RG1RC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_04 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LG1LD_1LE0LD_1LF0RA_0RG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1RG1RD_1RE0RD_1RF0LA_0LG0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_05 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_0RG0LF_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_0LG0RF_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_06 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1LF1RE_0RG0LA_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1RF1LE_0LG0RA_0LB0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_07 : ~halts (TM_from_str "1RB1RD_1RC1LC_1LD1LF_0LD1RE_0RC0RE_1LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_1RD1RF_0RD1LE_0LC0LE_1RA1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_08 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LE1LD_1RA---_1LB0RD_0RG0RF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0RE1RD_1LA---_1RB0LD_0LG0LF_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_09 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RG1LD_0RA0RD_0LG0LB_1LE---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LG1RD_0LA0LD_0RG0RB_1RE---_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_10 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LC1LD_1RB1RA_1RG1LF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RC1RD_1LB1LA_1LG1RF_0LB0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6415_11 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD---_1RE1LF_1LE1LA_1LG1RC_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD---_1LE1RF_1RE1RA_1RG1LC_0LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6415_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1LE_1LD0RC_0LE1RA_1LG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD1RE_1RD0LC_0RE1LA_1RG---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
