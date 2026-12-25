(* CTL7D_695.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 695) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_00 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_0RG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_0LG0RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_01 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RC0LD_1RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LC0RD_1LG1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA---_1LE0RA_1LF0LG_1RG0LE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA---_1RE0LA_1RF0RG_1LG0RE_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_03 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LG_1LE0RA_1LF1LA_1LC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RG_1RE0LA_1RF1RA_1RC0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_04 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LC0RB_0LG1RE_0LA0LF_1LE1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RC0LB_0RG1LE_0RA0RF_1RE1RD_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_05 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1LG_0LE---_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD1RG_0RE---_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_06 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LF_0LD0LE_1RA1RC_0RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0RF_0RD0RE_1LA1LC_0LG0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_07 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RA_1LB1LF_---0LF_1LG0RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LA_1RB1RF_---0RF_1RG0LC_1RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_08 : ~halts (TM_from_str "1RB0RF_0RC0RE_1RD0RA_1LE0LC_0LA0LE_1RG0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1LD0LA_1RE0RC_0RA0RE_1LG0LC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_09 : ~halts (TM_from_str "1RB0RF_0RC0RF_0LD---_1LE0RA_1LG1LF_0LE1RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LF_0RD---_1RE0LA_1RG1RF_0RE1LD_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_10 : ~halts (TM_from_str "1RB0RF_0RC0RF_1RD0LG_0RE1RA_1LF---_1LC1LA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LF_1LD0RG_0LE1LA_1RF---_1RC1RA_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD---_0LE1RE_0LF1LE_1RG0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD---_0RE1LE_0RF1RE_1LG0LD_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LE_1LE0RE_1RA0LC_---0RC_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RE_1RE0LE_1LA0RC_---0LC_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0RC_1LE0LC_1RA0LD_1RE0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0LC_1RE0RC_1LA0RD_1LE0LD_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_14 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1LD_1LE0LC_1RA1LD_---1RA_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1RD_1RE0RC_1LA1RD_---1LA_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_15 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_0LE1RA_1LC1LE_0RE1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RC_0RE1LA_1RC1RE_0LE1RC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_16 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_1LE1RA_1LC1LE_1RC0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RC_1RE1LA_1RC1RE_1LC0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_17 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LD_1RE1LA_1LF1LB_0LC1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RD_1LE1RA_1RF1RB_0RC1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_18 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LD_1RE1LA_1LF1LB_0LC1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RD_1LE1RA_1RF1RB_0RC1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_19 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_1LC1RD_0LA1LG_0LD---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RE_1RC1LD_0RA1RG_0RD---_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_695_20 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD0LD_1RE1LC_0RA0LC_1RG1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD0RD_1LE1RC_0LA0RC_1LG1LD_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_21 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD1RA_1LE1LA_1RC0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD1LA_1RE1RA_1LC0RD_1LG0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_22 : ~halts (TM_from_str "1RB0RF_0RC1LA_1RD1RB_1RE1LF_1LD0RG_1RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1LD1LB_1LE1RF_1RD0LG_1LB0RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_695_23 : ~halts (TM_from_str "1RB0RF_0RC1LC_0RD0LC_1RE---_1LF1RG_1LA0LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_0LD0RC_1LE---_1RF1LG_1RA0RF_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_695_24 : ~halts (TM_from_str "1RB0RF_0RC1LD_0RD0LG_1LE1RA_0LF---_1LC0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_0LD0RG_1RE1LA_0RF---_1RC0LG_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
