(* CTL7D_3576.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3576) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3576_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD1RB_1RE0RG_1LF0RF_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0LD1LB_1LE0LG_1RF0LF_1RA0RF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_01 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0LG_1LE1LA_1LF1LD_1LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0RG_1RE1RA_1RF1RD_1RA0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_02 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1LG_1LE0LG_1LA1RG_---1LD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD1RG_1RE0RG_1RA1LG_---1RD_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_03 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0LE_1RE1RF_1LF0RG_1RE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0RE_1LE1LF_1RF0LG_1LE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LC0RB_0RC1LE_1RD0LF_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RC0LB_0LC1RE_1LD0RF_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3576_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0RG_1LA0LG_0LA1LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE0LG_1RA0RG_0RA1RE_0RC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD---_1RD0RE_1LF1RB_1LA0LA_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD---_1LD0LE_1RF1LB_1RA0RA_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RE_0RA0LE_1RA1LD_1LC---_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1LE_0LA0RE_1LA1RD_1RC---_1RF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_08 : ~halts (TM_from_str "1RB0LF_1RC1LE_1LD0RE_1LA1LD_1RG1RF_1LD0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1RD0LE_1RA1RD_1LG1LF_1RD0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3576_09 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0LE_1LC0RA_1LG0RA_0LD---_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD0RE_1RC0LA_1RG0LA_0RD---_0RF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_10 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LA_1RA0LE_0LC0LD_---0RG_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RA_1LA0RE_0RC0RD_---0LG_1LG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_11 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD1LC_1LE0LD_1RF1RG_1RE0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD1RC_1RE0RD_1LF1LG_1LE0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_12 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LC0RD_---1RE_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RC0LD_---1LE_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3576_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RG_1RA0LE_1LB1LF_1RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1LG_1LA0RE_1RB1RF_1LA0RD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_15 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LF_1RE1RC_1LF0RA_0LB0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_0LD1RF_1LE1LC_1RF0LA_0RB0RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_16 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0LE0LD_1RE0RA_1LD1LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0RE0RD_1LE0LA_1RD1RF_0LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_17 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1RD_1RE---_0RC0RC_1LG0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1LD_1LE---_0LC0LC_1RG0RC_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_18 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LD1LC_0RA0LD_1RF---_1RA0RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RD1RC_0LA0RD_1LF---_1LA0LA_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_19 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_1RA1LE_---0LF_1RD0LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_1LA1RE_---0RF_1LD0RD_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_20 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LD1RC_1RB1LE_1LA0LD_0RC0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LF_1RD1LC_1LB1RE_1RA0RD_0LC0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_21 : ~halts (TM_from_str "1RB0LG_0LC1RG_1RF1LD_0LE1LG_0LC0LE_0RB---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LG_1LF1RD_0RE1RG_0RC0RE_0LB---_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_22 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RB_0LE1RG_1LF1RC_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LB_0RE1LG_1RF1LC_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_23 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RD_0RE0RA_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LD_0LE0LA_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3576_24 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RG_1LE1LD_0LF0LC_1LB---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LG_1RE1RD_0RF0RC_1RB---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
