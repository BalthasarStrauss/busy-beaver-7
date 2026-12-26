(* CTL7D_1845.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1845) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1845_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_1LC1LG_1RB0LC_0LF0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_1RC1RG_1LB0RC_0RF0RB_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LF1LD_0LE1LG_1LA0LC_0LD0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RF1RD_0RE1RG_1RA0RC_0RD0RB_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG0RD_---1LE_1LA1LG_0RB0LF_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG0LD_---1RE_1RA1RG_0LB0RF_0RE1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG0RD_1LA1LE_0LD---_0RB0LF_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG0LD_1RA1RE_0RD---_0LB0RF_0RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG0RD_1LA1LE_0LD---_0RB0LF_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG0LD_1RA1RE_0RD---_0LB0RF_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG1LD_0LE---_0RA0RB_1RE0LC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG1RD_0RE---_0LA0LB_1LE0RC_0LA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG1LD_1LE---_0RF0LA_0RB0LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG1RD_1RE---_0LF0RA_0LB0RB_1LE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_0LE---_0LB0LF_0RG0RB_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0RD_0RE---_0RB0RF_0LG0LB_1RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1845_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA1LD_0LE0LD_0RC1LC_0RG0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA1RD_0RE0RD_0LC1RC_0LG0LD_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA1LD_0LE0LD_0RC1LC_1RG0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA1RD_0RE0RD_0LC1RC_1LG0LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0RD_0LB1LE_1LD1LG_1RC0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0LD_0RB1RE_1RD1RG_1LC0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB1LD_0LE0LF_0LB1LA_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB1RD_0RE0RF_0RB1RA_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB1LD_0LE0LF_0RB1LA_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB1RD_0RE0RF_0LB1RA_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB1LD_1RE0LC_0LD1LA_---0RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB1RD_1LE0RC_0RD1RA_---0LG_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RC0LD_1LE1LD_0LF0LB_1RA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LC0RD_1RE1RD_0RF0RB_1LA1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RD0LB_0LE1LD_1LF1LD_0RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LD0RB_0RE1RD_1RF1RD_0LG0RB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RD0LD_0LE0RB_0LB1LD_1RE0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LD0RD_0RE0LB_0RB1RD_1LE0LG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RD0RD_---1LE_1LA1LG_0RB0LF_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LD0LD_---1RE_1RA1RG_0LB0RF_0RE1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_18 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD0LB_1RE0LG_0RA1LE_0RE0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RD0RB_1LE0RG_0LA1RE_0LE0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_19 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1RC_0RA1LE_0LG1RA_0RB---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RD1LC_0LA1RE_0RG1LA_0LB---_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_20 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE0RD_1RF1LB_1LF0LB_1RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RE0LD_1LF1RB_1RF0RB_1LA0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_21 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LB_1RC0LB_0RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0LA0RD_1RE1RB_1LC0RB_0LE0LG_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_22 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LB1RD_---1RE_1LF1RG_0RA0LE_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RB1LD_---1LE_1RF1LG_0LA0RE_0RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1845_23 : ~halts (TM_from_str "1RB1RF_1LC0RB_1LD0LD_1RA0RE_---0LC_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1RD0RD_1LA0LE_---0RC_1RG0LA_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1845_24 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RG0LD_1LE1LE_1RA0LB_0LB---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LG0RD_1RE1RE_1LA0RB_0RB---_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
