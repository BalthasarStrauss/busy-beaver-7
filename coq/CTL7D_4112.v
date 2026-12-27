(* CTL7D_4112.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4112) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4112_00 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_---1LB_1RF1RE_1LG1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LE_---1RB_1LF1LE_1RG1LD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4112_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RF_1LE0LB_1LB0LE_1RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LF_1RE0RB_1RB0RE_1LA0LF_0RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4112_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA---_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4112_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RC_1RE0RA_1LB0LD_1LE1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LC_1LE0LA_1RB0RD_1RE1RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4112_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LA_1LE0RF_1RB0LF_1LE0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD0RA_1RE0LF_1LB0RF_1RE0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4112_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LC_0LE0LC_1LA1LB_1RA---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RC_0RE0RC_1RA1RB_1LA---_1RG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4112_06 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_0RB1LE_1LC1RF_0LF0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LE_0LB1RE_1RC1LF_0RF0RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4112_07 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0LF_1LD0LE_0LF1LF_0RA1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0RF_1RD0RE_0RF1RF_0LA1RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4112_08 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD0LE_1RE0RA_1LF0LC_1LC0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD0RE_1LE0LA_1RF0RC_1RC0RF_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
