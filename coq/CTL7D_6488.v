(* CTL7D_6488.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6488) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6488_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LC0RD_---1LE_1LA1RA_0RB0RF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RC0LD_---1RE_1RA1LA_0LB0LF_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6488_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1RB_1RE1LE_1LA1LD_0RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD1LB_1LE1RE_1RA1RD_0LG0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6488_02 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD1RA_1LE1LD_1RC0LF_0LD1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_0RD1LA_1RE1RD_1LC0RF_0RD1RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
