(* CTL7D_4616.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4616) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4616_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LC_1RF0LE_1RA0LC_1RE0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1RC_1LF0RE_1LA0RC_1LE0LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4616_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1LC_1LE1RB_0RF0LE_1RC1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD1RC_1RE1LB_0LF0RE_1LC1LA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
