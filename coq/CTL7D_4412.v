(* CTL7D_4412.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4412) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4412_00 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA1LD_0RD0LC_1LF0RG_0LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA1RD_0LD0RC_1RF0LG_0RB0RA_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
