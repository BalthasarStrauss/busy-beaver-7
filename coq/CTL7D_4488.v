(* CTL7D_4488.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4488) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4488_00 : ~halts (TM_from_str "1RB1RE_0RC0LB_0LD---_0LE1LG_1RF1LD_0RA0LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RB_0RD---_0RE1RG_1LF1RD_0LA0RA_0LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4488_01 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1LC_---1LE_1RG0LF_1RC1LA_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1RC_---1RE_1LG0RF_1LC1RA_1LA0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4488_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LB_---1RE_1RF0RA_1LC1LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RB_---1LE_1LF0LA_1RC1RF_0LC1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
