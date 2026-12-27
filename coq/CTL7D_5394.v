(* CTL7D_5394.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5394) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_00 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LD1RC_1RE0LC_1RG1RF_0RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RD1LC_1LE0RC_1LG1LF_0LA0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_01 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_0LE1LC_0RA---_1RG0RC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_0RE1RC_0LA---_1LG0LC_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_02 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_0LE1LC_0RA---_1RG0RC_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_0RE1RC_0LA---_1LG0LC_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_03 : ~halts (TM_from_str "1RB0RB_1RC0LC_1RD0LB_1RE1RG_1RF0LA_1LC0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1LD0RB_1LE1LG_1LF0RA_1RC0RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_04 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RE_1LB0RA_0LA0LF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0LE_1RB0LA_0RA0RF_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_05 : ~halts (TM_from_str "1RB0RC_0LC0LC_---1RD_1LE0LE_1LF1LE_0RG0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RC_---1LD_1RE0RE_1RF1RE_0LG0RE_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_06 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LB0LB_1LF1LE_0RG0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RB0RB_1RF1RE_0LG0RB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_07 : ~halts (TM_from_str "1RB0RC_0LC1LE_---1RD_1LE0LB_1LF1LE_0RG0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RE_---1LD_1RE0RB_1RF1RE_0LG0RB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_08 : ~halts (TM_from_str "1RB0RC_0LC1RE_---1RD_1LE0LE_1LF1LE_0RG1LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_---1LD_1RE0RE_1RF1RE_0LG1RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5394_09 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RA_1LE1LD_1RG0LF_0RG0LC_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LA_1RE1RD_1LG0RF_0LG0RC_1LC1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_10 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LE1LE_1LF1LE_1RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RE1RE_1RF1RE_1LB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_1LE1LG_1LF0LB_0RE0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_1RE1RG_1RF0RB_0LE0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5394_12 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LE0LD_1LE1LB_0RF0LD_1RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_0RE0RD_1RE1RB_0LF0RD_1LA1LF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5394_13 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD1RA_1RE1LE_0RG0RF_1RC0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD1LA_1LE1RE_0LG0LF_1LC0LD_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_14 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE1LD_1RA0RG_1RF0LF_0RB0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE1RD_1LA0LG_1LF0RF_0LB0LC_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5394_15 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LA1LD_0LB1LE_1LF0RB_---0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RA1RD_0RB1RE_1RF0LB_---0RG_0LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_16 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RG_---1LE_0LF0RG_1LB1LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LG_---1RE_0RF0LG_1RB1RE_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_17 : ~halts (TM_from_str "1RB0RD_0LC0RC_1LD1LB_1RE0LG_0RF1RA_1RC---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LC_1RD1RB_1LE0RG_0LF1LA_1LC---_1RC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_18 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LE1RF_1LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RE1LF_1RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_19 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LF1LE_0RC0LG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RF1RE_0LC0RG_0LD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_20 : ~halts (TM_from_str "1RB0RD_1LC0LC_---1RA_1RE1RC_1LF1LF_1LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_---1LA_1LE1LC_1RF1RF_1RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_21 : ~halts (TM_from_str "1RB0RD_1LC1RB_---1RA_1RE1RC_1LE1LF_1LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---1LA_1LE1LC_1RE1RF_1RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_22 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD0LG_1LD0LE_1RF1LE_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1LD0RG_1RD0RE_1LF1RE_0LA0RD_1LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_23 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LD1LE_1RF1RE_1LB0LB_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_0RD1RE_1LF1LE_1RB0RB_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5394_24 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD---_1LD0LE_1RF1LE_0RA0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD---_1RD0RE_1LF1RE_0LA0RD_1LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
