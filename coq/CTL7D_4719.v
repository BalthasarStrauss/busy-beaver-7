(* CTL7D_4719.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4719) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4719_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LC_1RA1RB_1LF1RB_0RB0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RC_1LA1LB_1RF1LB_0LB0RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
