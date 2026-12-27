(* CTL7D_4450.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4450) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4450_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_0LA1LE_0RF0LG_0RC1RF_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_0RA1RE_0LF0RG_0LC1LF_0LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4450_01 : ~halts (TM_from_str "1RB1RD_0LB1LC_1LD1RA_1LE1RF_0LF1LG_1RA0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_1RD1LA_1RE1LF_0RF1RG_1LA0LF_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4450_02 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LE0LD_1LC0RE_1LA---_1LG0RA_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RE0RD_1RC0LE_1RA---_1RG0LA_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
