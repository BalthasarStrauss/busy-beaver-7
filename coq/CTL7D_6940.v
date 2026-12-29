(* CTL7D_6940.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6940) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6940_00 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD0LD_1LE1RA_1RF1LF_0LB0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD0RD_1RE1LA_1LF1RF_0RB0LC_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
