(* CTL7D_6468.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6468) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LF0LD_1RA0RD_1LF0RB_1LG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RF0RD_1LA0LD_1RF0LB_1RG---_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_01 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA1LD_0RA0LF_1RG0RC_0LD0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA1RD_0LA0RF_1LG0LC_0RD0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_02 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD---_1LD1LA_1RF0LA_1RD1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD---_1RD1RA_1LF0RA_1LD1RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6468_03 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0RC_1RE1LF_1LE1LA_1LC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD0LC_1LE1RF_1RE1RA_1RC1LG_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RA0LD_1LE0LF_0RD1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LA0RD_1RE0RF_0LD1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD1RA_1LE1LA_0LD1LC_---0RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD1LA_1RE1RA_0RD1RC_---0LG_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_06 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LD_1LD1LB_1LG1RA_0RC0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0RD_1RD1RB_1RG1LA_0LC0LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_07 : ~halts (TM_from_str "1RB1RF_1RC1RB_1RD1RA_1LE1LA_0LD1LC_---0RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1LD1LA_1RE1RA_0RD1RC_---0LG_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6468_08 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RD1LB_0LE0RA_1LC1LF_0LB---_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_0LD1RB_0RE0LA_1RC1RF_0RB---_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6468_09 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LF_0RE0RD_1RF1LC_1LF1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RF_0LE0LD_1LF1RC_1RF1RB_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
