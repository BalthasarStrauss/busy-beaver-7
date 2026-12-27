(* CTL7D_5445.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5445) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5445_00 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1LE1LD_1RC0LF_0LD0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD1LA_1RE1RD_1LC0RF_0RD0LF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5445_01 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0LF_1RE0RF_1LF0RG_0LA0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0RF_1LE0LF_1RF0LG_0RA0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5445_02 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD1LB_---1RE_1RA0RD_1LC0LA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LD1RB_---1LE_1LA0LD_1RC0RA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5445_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_1RD0LE_0LB0RF_1RA---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE1RD_1LD0RE_0RB0LF_1LA---_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5445_04 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0RD_1LA1RE_1RF1RC_1RG1LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0LD_1RA1LE_1LF1LC_1LG1RA_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5445_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD0LB_---1LE_1LF1RE_0RA0RB_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD0RB_---1RE_1RF1LE_0LA0LB_1RC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5445_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LD_1RE1LC_0RF0RA_---1RC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0RD_1LE1RC_0LF0LA_---1LC_0LA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
