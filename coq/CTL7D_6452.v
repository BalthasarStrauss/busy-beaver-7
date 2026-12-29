(* CTL7D_6452.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6452) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_00 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA1LD_1LE0LD_0RF0RG_---0RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA1RD_1RE0RD_0LF0LG_---0LG_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_01 : ~halts (TM_from_str "1RB1RF_0LC1RE_1LA1LD_1LC0LE_0RA1RB_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_1RA1RD_1RC0RE_0LA1LB_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_02 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LF0LD_1RE1LG_0RA1LE_1RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0RF0RD_1LE1RG_0LA1RE_1LA0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RB0LD_0LE---_0RE1RF_1LG1RB_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1LB0RD_0RE---_0LE1LF_1RG1LB_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD1RC_0RF1LE_0LD1LB_0RC0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD1LC_0LF1RE_0RD1RB_0LC0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_---0LD_0LE1LF_0RE1LA_1RG0LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_---0RD_0RE1RF_0LE1RA_1LG0RC_0LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6452_06 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RF0LD_1LE---_0LF1LB_1RA0RF_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LF0RD_1RE---_0RF1RB_1LA0LF_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
