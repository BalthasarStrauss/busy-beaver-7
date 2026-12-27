(* CTL7D_4749.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4749) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4749_00 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RC_0RB1LE_1LF0LD_1RA0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD1LC_0LB1RE_1RF0RD_1LA0LC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4749_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1RE_0RC0LD_1LF1LE_0RA1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1LE_0LC0RD_1RF1RE_0LA1LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
