(* CTL7D_5274.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5274) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RB_1LE0LD_0RA0LC_0RD1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LB_1RE0RD_0LA0RC_0LD1LA_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_01 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_0RG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_0LG0LD_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_02 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_1RG0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_1LG0LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LE0LD_0RC1RD_0LF0LE_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RE0RD_0LC1LD_0RF0RE_1LA0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_04 : ~halts (TM_from_str "1RB1RG_0LC1LC_1LE0RD_1LC0LD_0RF0LD_1RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RC_1RE0LD_1RC0RD_0LF0RD_1LC1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RB0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LB0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5274_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_0LC1LD_1RF1RE_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RE0RD_0RC1RD_1LF1LE_1LA1RB_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5274_07 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LE0LD_0LC1LD_1RF1RE_1RA1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RE0RD_0RC1RD_1LF1LE_1LA1RB_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_08 : ~halts (TM_from_str "1RB1RG_1LC1LC_1LD1LC_1LE0LC_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1RD1RC_1RE0RC_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_09 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RF1LD_1LE1RB_1LC0LC_0RA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1LF1RD_1RE1LB_1RC0RC_0LA1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_10 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LE1RB_1RF1LC_1LD0LD_0RA1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1RE1LB_1LF1RC_1RD0RD_0LA1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5274_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LB_1RE---_0RA1RF_0RE1RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RB_1LE---_0LA1LF_0LE1LE_1LE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_12 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RF1LD_1LE1LD_1LC0LC_0RA0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LF1RD_1RE1RD_1RC0RC_0LA0RB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5274_13 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_1RE0LD_0RC0LF_0LE1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LA_1LE0RD_0LC0RF_0RE1RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LA_0LF0LE_1RD1LD_1RB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RA_0RF0RE_1LD1RD_1LB0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5274_15 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0LA0LE_1RD1LD_1RB0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LA_0RA0RE_1LD1RD_1LB0RF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
