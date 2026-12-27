(* CTL7D_5691.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5691) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5691_00 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1LD_1LE1LD_1LF1RE_0RG0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LD1RD_1RE1RD_1RF1LE_0LG0RC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5691_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LB1RD_---1RE_1LB0RE_0RA1LF_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RB1LD_---1LE_1RB0LE_0LA1RF_0LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5691_02 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_0RF1RA_0RA---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_0LF1LA_0LA---_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5691_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LA0LD_1LE---_1LF0LE_0LC1LG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RA0RD_1RE---_1RF0RE_0RC1RG_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5691_04 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RG_0LB0LE_0RG0LF_0LD0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LG_0RB0RE_0LG0RF_0RD0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5691_05 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1RD_1LF1LB_0RF1LG_---0RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1LD_1RF1RB_0LF1RG_---0LA_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
