(* CTL7D_4736.v — 8 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4736) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_00 : ~halts (TM_from_str "1RB1RG_0RC1LD_0RD1RF_1LE1LB_1LC0RA_1RC0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_0LD1LF_1RE1RB_1RC0LA_1LC0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_01 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_1LA1RE_1RF1RD_0LB---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_1RA1LE_1LF1LD_0RB---_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4736_02 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LB_1LE---_1LF0RG_1LG0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RB_1RE---_1RF0LG_1RG0RF_1LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_---0LD_0LE0RA_1LA1LE_1LD0RD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---0RD_0RE0LA_1RA1RE_1RD0LD_0LB0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_1RB1RE_1LF1RD_0RE0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA1LD_1LB1LE_1RF1LD_0LE0RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RE_0RB0LD_1LF1LE_1RB1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LE_0LB0RD_1RF1RE_1LB1LF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD1RA_1LB1LE_0RF0LD_1LD1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD1LA_1RB1RE_0LF0RD_1RD1LF_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4736_07 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1LC_1LF1RE_1RC1RD_0RB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD1RC_1RF1LE_1LC1LD_0LB0RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
