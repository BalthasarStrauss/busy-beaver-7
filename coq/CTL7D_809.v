(* CTL7D_809.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 809) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_809_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LE0LB_1LB0LE_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0LF_1RE0RB_1RB0RE_1LA0LG_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD---_1RF1LB_1RD0LD_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD---_1LF1RB_1LD0RD_1RG0RA_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RC_0LE1LD_1RF0LE_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0LC_0RE1RD_1LF0RE_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RG_0RA1LB_1LF0LB_1LA---_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0LG_0LA1RB_1RF0RB_1RA---_0LC1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RG_0RE1LB_1LF0LB_1LA---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0LG_0LE1RB_1RF0RB_1RA---_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RG_1LB0RC_1LF0LB_1LA---_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD0LG_1RB0LC_1RF0RB_1RA---_0LA1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RA_0LF1LE_1LB0LD_1LB1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD1LA_0RF1RE_1RB0RD_1RB1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RA_0LF1LE_1LB0LD_1RF1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD1LA_0RF1RE_1RB0RD_1LF1LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RA_1RF1LE_1LB0LD_1RD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD1LA_1LF1RE_1RB0RD_1LD0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RF_1LA1LB_1LD0LB_0LA---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0RD1LF_1RA1RB_1RD0RB_0RA---_0LA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD0RF_1LE---_1LB0LB_1RC1RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD0LF_1RE---_1RB0RB_1LC1LG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RF_1LF0LB_1RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LF_1RF0RB_1LA1LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_0LF0LB_0LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_0RF0RB_0RC0LD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_0LF0LB_0LC0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_0RF0RB_0RC0LF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_0LF0LB_0LD0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_0RF0RB_0RD0LD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_15 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_0LF0LB_1LB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_0RF0RB_1RB0LD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_16 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_0LF0LB_1LB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_0RF0RB_1RB0LF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_17 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_1LF0LB_1RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_1RF0RB_1LA0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_18 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_1LF0LB_1RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_1RF0RB_1LA1LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_19 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1LE_1LB1RG_1RF0LB_0LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1RE_1RB1LG_1LF0RB_0RC0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_20 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1RF_1LE1RA_1LB0LB_0RE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1LF_1RE1LA_1RB0RB_0LE1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_809_21 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RD_1RA0LE_0LC1LF_1LB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LD_1LA0RE_0RC1RF_1RB0RF_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_22 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1LC_1LF1LE_0LC0LB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1RC_1RF1RE_0RC0RB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_23 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_1LE0LD_0LF0LB_1RF0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_1RE0RD_0RF0RB_1LF0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_809_24 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RA_1RF1LB_1LD0LB_0LD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LA_1LF1RB_1RD0RB_0RD0RC_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
