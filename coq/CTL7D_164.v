(* CTL7D_164.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 164) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RD0LC_0LE1RF_0LF1LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LD0RC_0RE1LF_0RF1RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE1LD_1LE0LF_1LF0RA_1RC0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RE1RD_1RE0RF_1RF0LA_1LC0RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_02 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD1LC_0RE0LG_0RF1RA_0RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1RD1RC_0LE0RG_0LF1LA_0LA0RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_03 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1LD_0LB1LG_0RA0RF_1RA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1RD_0RB1RG_0LA0LF_1LA0RC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_04 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1LD_0LB1LG_0RA0RF_1RA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1RD_0RB1RG_0LA0LF_1LA0LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_05 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RE1LD_0LB1LG_1LE0RF_1RA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RC_1LE1RD_0RB1RG_1RE0LF_1LA0LA_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_06 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RD1LC_0LB1RE_1RG0RF_1LD0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LD1RC_0RB1LE_1LG0LF_1RD0LD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_164_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA1LD_1LB1LA_1LD0RF_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA1RD_1RB1RA_1RD0LF_1RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_164_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RD1LD_1LB1RE_1LD0RF_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LD1RD_1RB1LE_1RD0LF_1RG0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_09 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_1RE0LF_1RC1LC_---0LB_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_1LE0RF_1LC1RC_---0RB_0LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_10 : ~halts (TM_from_str "1RB1RE_1LC1RA_---0LD_1RE1LF_0RB0RF_1LD0LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_---0RD_1LE1RF_0LB0LF_1RD0RG_1RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_11 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RD0LD_0RA0RE_1LF1RD_0LG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LD0RD_0LA0LE_1RF1LD_0RG---_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_12 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1LC0LF_0RC1RG_1LD1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1RC0RF_0LC1LG_1RD1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_164_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA1RB_0RE---_1RF0RF_1LG0LC_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA1LB_0LE---_1LF0LF_1RG0RC_0RG0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RA0LB_1RF1RC_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_0LA0RB_1LF1LC_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_164_15 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LD1LC_1RA0RB_0RD0LF_---1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RD1RC_1LA0LB_0LD0RF_---1RG_0RE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_16 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LE1RD_0LF0LE_1RF0LD_0RB0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RE1LD_0RF0RE_1LF0RD_0LB0LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_17 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0LB1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_18 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RE0LD_1LE1LF_0RD1RA_0RF1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LE0RD_1RE1RF_0LD1LA_0LF1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_19 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_1RF0LC_0LD1LB_0RG0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_1LF0RC_0RD1RB_0LG0RF_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_20 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_0RC0RA_0LF1RG_0LA0LG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_0LC0LA_0RF1LG_0RA0RG_1RE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_164_21 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RG_0RC1RA_0LF1RG_0LA0LG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LG_0LC1LA_0RF1LG_0RA0RG_1RE1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_164_22 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LA_0LA1LD_1RG0RF_1RB1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1RA_0RA1RD_1LG0LF_1LB1LA_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_23 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RF_1RD0RA_1LF0LG_0RC0LE_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LF_1LD0LA_1RF0RG_0LC0RE_0RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_164_24 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD0LA_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0RD0RA_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
