(* CTL7D_009.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 9) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1RC_0RC1LE_1LA0LD_1RG0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1LC_0LC1RE_1RA0RD_1LG0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_009_01 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RA_0RF0LE_1RG0LF_1LG0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LA_0LF0RE_1LG0RF_1RG0RG_1LC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_02 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD1LE_1LD1RE_1RA1RF_---1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD1RE_1RD1LE_1LA1LF_---1RG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1LF_1LE1RD_1RA0LC_0LA0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0RD1RF_1RE1LD_1LA0RC_0RA0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_04 : ~halts (TM_from_str "1RB0RE_1RC1RD_0LB---_1LE1LF_1RF0LE_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_0RB---_1RE1RF_1LF0RE_1RG0LA_1RD0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_0RD0RA_1LE0RG_1LF0LD_0RB0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_0LD0LA_1RE0LG_1RF0RD_0LB0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_009_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD---_1LE0LF_1LF1LD_1RA0LE_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_0LD---_1RE0RF_1RF1RD_1LA0RE_1LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_07 : ~halts (TM_from_str "1RB0RF_1LC---_0LC1RD_1RE0LC_1RF0RG_1LD0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RC1LD_1LE0RC_1LF0LG_1RD0LE_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_009_08 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LE1LD_1LB1LG_1RF1LD_0RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RE1RD_1RB1RG_1LF1RD_0LA1LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_009_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LC0LG_1RB0LC_1LD1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_1RC0RG_1LB0RC_1RD1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
