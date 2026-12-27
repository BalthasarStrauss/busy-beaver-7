(* CTL7D_5750.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5750) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5750_00 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0LD_0RE0LC_1RF0RA_0LB1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0RD_0LE0RC_1LF0LA_0RB1LE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5750_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_0RF0LE_0LD1LD_1RA0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0RD_0LF0RE_0RD1RD_1LA0LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
