(* CTL7D_4604.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4604) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4604_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LD_1RA1RF_0RA0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0RD_1LA1LF_0LA0LC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
