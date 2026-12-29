(* CTL7D_6482.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6482) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6482_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1LE1LB_0RF1LD_---1RA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1RE1RB_0LF1RD_---1LA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
