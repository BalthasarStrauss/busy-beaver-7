(* CTL7D_6969.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6969) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_00 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_01 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RB_---0LE_1LF0LB_0RA1LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LB_---0RE_1RF0RB_0LA1RG_1RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_---0RD_0RF1LE_1LD1RG_1RA1LF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_---0LD_0LF1RE_1RD1LG_1LA1RF_0RG0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6969_03 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF0LD_0RE1LA_1RA0LB_0RE0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF0RD_0LE1RA_1LA0RB_0LE0LC_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_0LD1RE_0RG0LC_0RF0LD_0RD---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0RD1LE_0LG0RC_0LF0RD_0LD---_1RG1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6969_05 : ~halts (TM_from_str "1RB1RC_1RC1RB_0RD0RA_1RE1RG_1LF1LE_0RB0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_0LD0LA_1LE1LG_1RF1RE_0LB0RE_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6969_06 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RC1LA_0RG1RE_0RF0LB_1RD---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LC1RA_0LG1LE_0LF0RB_1LD---_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6969_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LA_0RF1RE_0RC0RG_0RA1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_1LD1RA_0LF1LE_0LC0LG_0LA1LD_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_08 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_1LC0RE_---0RF_0RC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_1RC0LE_---0LF_0LC0RD_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_09 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0LC_0RE0RD_0LF0LG_1LF1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0RC_0LE0LD_0RF0RG_1RF1RC_0RA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_10 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF1RE_0RG0LA_0RC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF1LE_0LG0RA_0LC0RD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_11 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RG0RE_---0RF_0RC0LD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LG0LE_---0LF_0LC0RD_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6969_12 : ~halts (TM_from_str "1RB1RE_1LC1RG_---0LD_0RE0LE_1LF0LB_1RE0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_---0RD_0LE0RE_1RF0RB_1LE0RG_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6969_13 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE1LD_0LC0RE_0RA1LB_1RG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE1RD_0RC0LE_0LA1RB_1LG0RG_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_14 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD---_1LE0RD_1RA0LB_1RD0RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD---_1RE0LD_1LA0RB_1LD0LB_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_15 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RA_1LE0LE_1RB0LD_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LA_1RE0RE_1LB0RD_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6969_16 : ~halts (TM_from_str "1RB1RG_1RC0RD_0RD1RA_1LD0RE_0LA0LF_1LE1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0LD1LA_1RD0LE_0RA0RF_1RE1RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
